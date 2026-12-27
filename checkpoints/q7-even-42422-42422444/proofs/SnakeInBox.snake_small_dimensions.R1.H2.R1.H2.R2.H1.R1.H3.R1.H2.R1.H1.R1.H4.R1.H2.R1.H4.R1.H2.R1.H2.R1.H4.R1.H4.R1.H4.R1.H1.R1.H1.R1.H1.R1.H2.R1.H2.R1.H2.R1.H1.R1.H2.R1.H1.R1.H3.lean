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
private def s18490 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822194192156302082076) (lf 90117) (lf 90117)) (node (lf 8265006124671624741008) (lf 136355147104376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114362968260804) (lf 7674566195271317061658) (lf 114362968260804) (lf 114362968260804)) (lf 3195205)) (node (node (lf 1138699) (lf 100062269456424) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458404) (lf 828744803935240200) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966907031) (lf 1044931881579446308) (lf 14966907031) (lf 14966907031)) (lf 1035911486239457304)) (node (node (lf 1204243) (lf 981894681472860204) (lf 1204243) (lf 1204243)) (node (lf 855785096552530070) (lf 7231799293808627335180) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 196819964190790) (lf 891820484265033796) (lf 196819964190790) (lf 196819964190790)) (lf 136347495333899)) (node (node (lf 828750302635262088) (lf 136355146301492) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 55531042086981) (lf 7305649324896429572116) (lf 55531042086981) (lf 55531042086981)) (lf 3227913) (lf 837764098891808792))) (node (node (node (lf 1335431) (lf 7822239228152575868956) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 114359947362336) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040730831) (lf 7453277323980437848090) (lf 16040730831) (lf 16040730831)) (lf 3440993)) (node (node (lf 6346382602072256233604) (lf 954873077803057192) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1044923083607244808) (lf 4228243499) (lf 4228243499)) (node (lf 12691900407449987383320) (lf 7231916401692590342182) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3489988619)) (node (node (lf 46731190542357) (lf 9150593961442522431532) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 7305631306099873546252) (lf 105015911276715) (lf 105015911276715)) (lf 15638249672) (lf 1008911878707740736)) (node (node (lf 1279038238836817932) (lf 1035937877941076040) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 7674737328758622568468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3326231) (lf 1008889885857579032))) (node (node (node (lf 4630683653) (lf 981901277468983324) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1507416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085556937) (lf 747685504979615776) (lf 123709085556937) (lf 123709085556937)) (lf 3441009)) (node (node (lf 1433745) (lf 136354072559656) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 828759097586614280) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070927) (lf 7305703380186586021930) (lf 14967070927) (lf 14967070927)) (lf 9328951336)) (node (node (lf 10256524826167014998022) (lf 954868679756480564) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819292319) (lf 7674737324360576057356) (lf 12819292319) (lf 12819292319)) (lf 16040911023) (lf 1035944471588290644)) (node (node (lf 4228112407) (lf 1053952276852965440) (lf 4228112407) (lf 4228112407)) (node (lf 12101460473106039095364) (lf 6493992586751244533782) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3211559) (lf 9150449835259330035736))) (node (node (node (lf 1122439) (lf 918828887084204072) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 5682263782215928414216) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 6494001601647080685604) (lf 1744981) (lf 1744981)) (lf 83571943604235)) (node (node (lf 2214731785) (lf 7084369473998944649260) (lf 2214731785) (lf 2214731785)) (node (lf 837769598262853778) (lf 7674728314962298044424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101313232) (lf 8781587024572645507120) (lf 15101313232) (lf 15101313232)) (lf 12482674699)) (node (node (lf 48930482233365) (lf 116554944118836) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194036617376) (lf 7231817312605183361044) (lf 869299194036617376) (lf 869299194036617376)) (lf 2040040) (lf 6715317487938654404632)) (node (node (lf 53330676293657) (lf 1008916274405441608) (lf 53330676293657) (lf 53330676293657)) (node (lf 129206375243971) (lf 101165136805910) (lf 129206375243971) (lf 129206375243971)) (lf 3473717) (lf 9150593950447406153752)))) (node (node (node (node (lf 155659) (lf 819740897712701468) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 114358336749576) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 6272640667264605274138) (lf 5436465223) (lf 5436465223)) (lf 3260743)) (node (node (lf 614411) (lf 116560715481128) (lf 614411) (lf 614411)) (node (lf 11879686315) (lf 1044917586049024008) (lf 11879686315) (lf 11879686315)) (node (lf 14899789974) (lf 7674737337554715590692) (lf 14899789974) (lf 14899789974)) (lf 774704906874748956)) (node (node (lf 10134659219) (lf 981901278542725164) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 6051225687487578062860) (lf 106115288719513) (lf 106115288719513)) (node (lf 128108608643239) (lf 999906875724726340) (lf 128108608643239) (lf 128108608643239)) (lf 100064618643510)) (node (node (lf 120409073885339) (lf 954863183272247350) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853827) (lf 7010510426915794632724) (lf 117111478853827) (lf 117111478853827)) (lf 3195149) (lf 981879286967664664))) (node (node (node (lf 1597579) (lf 954865386053599260) (lf 1597579) (lf 1597579)) (node (lf 29140078338053) (lf 96768163708966) (lf 29140078338053) (lf 29140078338053)) (node (lf 14966972615) (lf 891797394520850458) (lf 14966972615) (lf 14966972615)) (lf 3391845)) (node (node (lf 7527046286980775231620) (lf 954875276826345512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 7305649318299359805448) (lf 11879702699) (lf 11879702699)) (node (lf 122060489244826) (lf 1044931881713664038) (lf 122060489244826) (lf 122060489244826)) (lf 12482576395)) (node (node (lf 117108257235091) (lf 954863182198259764) (lf 117108257235091) (lf 117108257235091)) (node (lf 1532061) (lf 1044925282898968588) (lf 1532061) (lf 1532061)) (lf 131407411765419) (lf 1035933476472012864)) (node (node (lf 10537361549) (lf 1117004870257147980) (lf 10537361549) (lf 10537361549)) (node (lf 8486430125394151096454) (lf 8191291198819703324692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3293467) (lf 1116976278525083672))) (node (node (node (lf 11074084997) (lf 119857237229596) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 5460866824533992112136) (lf 127005875298467) (lf 127005875298467)) (node (lf 941365585509941392) (lf 891813892027105312) (lf 941365585509941392) (lf 941365585509941392)) (lf 3539313)) (node (node (lf 1302663) (lf 136355146301480) (lf 1302663) (lf 1302663)) (node (lf 4362477609) (lf 7674638242969750470664) (lf 4362477609) (lf 4362477609)) (node (lf 1827023) (lf 882806693846089776) (lf 1827023) (lf 1827023)) (lf 136347495235595)) (node (node (lf 12282175639) (lf 1035933474257109044) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028272) (lf 127552744783884) (lf 175926223028272) (lf 175926223028272)) (lf 24696963120) (lf 136354072682616)) (node (node (lf 12819112095) (lf 119859653148736) (lf 12819112095) (lf 12819112095)) (node (lf 128107132035271) (lf 6494001593950499291158) (lf 128107132035271) (lf 128107132035271)) (lf 3457321) (lf 9150503878454858579992))) (node (node (node (lf 1122313) (lf 94564711235624) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 6272559592575707807752) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522401300) (lf 747687704002871332) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 774702707851493400)) (node (node (lf 5436088337) (lf 900822191598796844) (lf 5436088337) (lf 5436088337)) (node (lf 169328347742228) (lf 891787498916200456) (lf 169328347742228) (lf 169328347742228)) (node (lf 15772475619) (lf 936857586492899398) (lf 15772475619) (lf 15772475619)) (lf 116557292929076)) (node (node (lf 84122774184073) (lf 123159932829748) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 6051252713483388846100) (lf 13624713411) (lf 13624713411)) (lf 1949918) (lf 702645111464624152)) (node (node (lf 87046201075363972919787536) (lf 1117004865827799116) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8634058124478226456714) (lf 891795195497594902) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3424567) (lf 774704900767809564)))) (node (node (node (node (lf 548899) (lf 918820090991247388) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 12349177868) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 828755800259641370) (lf 6375989323) (lf 6375989323)) (lf 3490125)) (node (node (lf 1663115) (lf 15704997928) (lf 1663115) (lf 1663115)) (node (lf 11879686285) (lf 6493947543058389352456) (lf 11879686285) (lf 11879686285)) (node (lf 53332287332377) (lf 8191291207615796346916) (lf 53332287332377) (lf 53332287332377)) (lf 864776894657298443)) (node (node (lf 10403111059) (lf 1053958872580653100) (lf 10403111059) (lf 10403111059)) (node (lf 105565532897432) (lf 7305604284502109274124) (lf 105565532897432) (lf 105565532897432)) (node (lf 131407143526599) (lf 127556637098054) (lf 131407143526599) (lf 131407143526599)) (lf 12483067915)) (node (node (lf 8043618172539877081226) (lf 105565599334464) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289221) (lf 7231916391796985692180) (lf 117111747289221) (lf 117111747289221)) (lf 3244303) (lf 9150359763266782461976))) (node (node (node (lf 7158066364012550996100) (lf 864776897073512476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 15570616358) (lf 94569074278532) (lf 94569074278532)) (node (lf 6510223439) (lf 6125057710773940551712) (lf 6510223439) (lf 6510223439)) (lf 3539301)) (node (node (lf 647185) (lf 119860995194920) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 6494001586253917896712) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 7674701309857208188966) (lf 1826911) (lf 1826911)) (lf 112159246352424)) (node (node (lf 702645114753925252) (lf 109963645616180) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564735) (lf 1044928581433901068) (lf 1564735) (lf 1564735)) (lf 130857655943338) (lf 119860189790215)) (node (node (lf 10537312397) (lf 1117009268303659092) (lf 10537312397) (lf 10537312397)) (node (lf 40136939708425) (lf 1071938082557329428) (lf 40136939708425) (lf 40136939708425)) (lf 3490077) (lf 918836588766134296))) (node (node (node (lf 11074183301) (lf 1035913683048103964) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 6124949611188743929864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1745107) (lf 7674728328156437577760) (lf 1745107) (lf 1745107)) (lf 3449251)) (node (node (lf 1695903) (lf 900814488306352172) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 882806691161735176) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690018337) (lf 7305766433879904206896) (lf 53332690018337) (lf 53332690018337)) (lf 954857684640038923)) (node (node (lf 1253401) (lf 1008916274136809524) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 6124994653782087483412) (lf 175926222913568) (lf 175926222913568)) (lf 1859763) (lf 123154631262304)) (node (node (lf 14966579355) (lf 1035933474257403968) (lf 14966579355) (lf 14966579355)) (node (lf 128106595131529) (lf 7305676347593705472022) (lf 128106595131529) (lf 128106595131529)) (lf 3244331) (lf 8486457120597125791768))) (node (node (node (lf 79791760605864921497911300) (lf 12482674728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695816810634) (lf 7231790284410349322248) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295908548) (lf 7305676355290286866468) (lf 14295908548) (lf 14295908548)) (lf 102264783036440)) (node (node (lf 11879456909) (lf 128655344107564) (lf 11879456909) (lf 11879456909)) (node (lf 170427993604118) (lf 936823495189987336) (lf 170427993604118) (lf 170427993604118)) (node (lf 15772442787) (lf 114361558040656) (lf 15772442787) (lf 15772442787)) (lf 9060515892)) (node (node (lf 101715094462601) (lf 123152013983796) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161600707) (lf 7305631310497920057364) (lf 14161600707) (lf 14161600707)) (lf 3162371) (lf 83566373699608)) (node (node (lf 123708011454621) (lf 1053965472334872660) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 999881586957287446) (lf 44535388921869) (lf 44535388921869)) (lf 3375425) (lf 119857236738076)))) (node (node (node (node (lf 1204357) (lf 85768618278940) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 9932832788) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 7674611231267590848538) (lf 7449862223) (lf 7449862223)) (lf 3539285)) (node (node (lf 81000833945388945089052676) (lf 1008911876090232872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 828750301493461000) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769417) (lf 127554355396644) (lf 66526963769417) (lf 66526963769417)) (lf 94567060045864)) (node (node (lf 14161240211) (lf 128657491591212) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780440) (lf 8781343810401557757964) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1071983720075411622) (lf 1071971067906162768) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 136351925075979)) (node (node (lf 15944730714125) (lf 954873084648259656) (lf 15944730714125) (lf 15944730714125)) (node (lf 954873085387358340) (lf 101165002588180) (lf 954873085387358340) (lf 954873085387358340)) (lf 3211543) (lf 900803493190074392))) (node (node (node (lf 4630585349) (lf 7822320292945868685340) (lf 4630585349) (lf 4630585349)) (node (lf 11544076420) (lf 114361021104176) (lf 11544076420) (lf 11544076420)) (node (lf 6510223377) (lf 8191093047033168429088) (lf 6510223377) (lf 6510223377)) (lf 3457383)) (node (node (lf 647215) (lf 123159932829736) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 747672310840082440) (lf 16040452263) (lf 16040452263)) (node (lf 1843423) (lf 7674755353052736733222) (lf 1843423) (lf 1843423)) (lf 14630838312)) (node (node (lf 954848892909928580) (lf 123157785346100) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575599) (lf 891813890684928012) (lf 12953575599) (lf 12953575599)) (lf 16040943847) (lf 112159246549068)) (node (node (lf 4228128799) (lf 123157785378912) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 7305631311597431685142) (lf 48933703852101) (lf 48933703852101)) (lf 3178789) (lf 128655343943704))) (node (node (node (lf 73735) (lf 819749693805658152) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 7453115184498247565320) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794259) (lf 936836689329520672) (lf 1794259) (lf 1794259)) (lf 3187075)) (node (node (lf 1140957193) (lf 1008900880973856812) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 127555697967112) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457315872) (lf 891809489148756016) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 94567060504620)) (node (node (lf 18143619768329) (lf 1008918473160097844) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526449) (lf 675621313871790100) (lf 12953526449) (lf 12953526449)) (lf 25233924184) (lf 126452897726564)) (node (node (lf 1318945) (lf 1008926176720977992) (lf 1318945) (lf 1318945)) (node (lf 1044949476249747592) (lf 792716003695263766) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3457325) (lf 128657491427352))) (node (node (node (lf 7379382255801213173892) (lf 14630158376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 5903633718300100444168) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295793812) (lf 7231916400593078714404) (lf 14295793812) (lf 14295793812)) (lf 954846692946640920)) (node (node (lf 14026940553) (lf 8265006130714777223212) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 6051198665889813790732) (lf 105015777091751) (lf 105015777091751)) (node (lf 195719848296484) (lf 891817185730150462) (lf 195719848296484) (lf 195719848296484)) (lf 15703900167)) (node (node (lf 6789122479188201341064) (lf 126450683117620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 6272631656766815633428) (lf 1613893) (lf 1613893)) (lf 3449251) (lf 83569594925080)) (node (node (lf 7084274890716363292816) (lf 123159932862560) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 114912724082885) (lf 6272613645666841002010) (lf 114912724082885) (lf 114912724082885)) (lf 3506497) (lf 128653329760284))))) (node (node (node (node (node (lf 155653) (lf 981879287236100124) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 1035951066443448416) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 114362968260748) (lf 720660608680460314) (lf 114362968260748) (lf 114362968260748)) (lf 3162439)) (node (node (lf 106507) (lf 105565599039528) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 7231799291609604079624) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14899888326) (lf 936849888569327652) (lf 14899888326) (lf 14899888326)) (lf 85770966990876)) (node (node (lf 1543675923) (lf 900814490185564204) (lf 1543675923) (lf 1543675923)) (node (lf 828762948696850582) (lf 7305586270103599759372) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 196819964190758) (lf 1044943978355015748) (lf 196819964190758) (lf 196819964190758)) (lf 864791193073483830)) (node (node (lf 1269787) (lf 900822192269885494) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 7674584206371291693076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3260681) (lf 7084324427007554584600))) (node (node (node (lf 1597575) (lf 864793393506025500) (lf 1597575) (lf 1597575)) (node (lf 29139809902597) (lf 10738139168) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893198023) (lf 7453340374375221149722) (lf 13893198023) (lf 13893198023)) (lf 3490145)) (node (node (lf 7526974222789667537028) (lf 119860189790248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 6125057697579801018376) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066955) (lf 7305703377987562766374) (lf 122610245066955) (lf 122610245066955)) (lf 9328558120)) (node (node (lf 46732801155093) (lf 1035922479141126188) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 7674566187574735667212) (lf 105015911211163) (lf 105015911211163)) (lf 16644907208) (lf 1008911876090232843)) (node (node (lf 1279039888305586188) (lf 128656283746376) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736546106405347334) (lf 891794095985967124) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3195163) (lf 83569595023384))) (node (node (node (lf 4630814725) (lf 954848889621086236) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1900728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085556881) (lf 7305703374689027883040) (lf 123709085556881) (lf 123709085556881)) (lf 3457393)) (node (node (lf 1695889) (lf 123152013983784) (lf 1695889) (lf 1695889)) (node (lf 3288703017) (lf 7010555456314998652936) (lf 3288703017) (lf 3288703017)) (node (lf 1827035) (lf 1044931881982099498) (lf 1827035) (lf 1827035)) (lf 126452897726504)) (node (node (lf 10256632912558071889926) (lf 119859652853812) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7084410014100092207262) (lf 891789697939456012) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1076488969238724782) (lf 128657088667732)) (node (node (lf 6375596055) (lf 981901279884902464) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039078920) (lf 7305649325995941199894) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3227943) (lf 7822320290746845429784))) (node (node (node (lf 1237127) (lf 954857684640038952) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 5903624711100845686792) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933972254741) (lf 828753601907441700) (lf 48933972254741) (lf 48933972254741)) (lf 100064618266635)) (node (node (lf 3288473609) (lf 7822239236948668891180) (lf 3288473609) (lf 3288473609)) (node (lf 20669964324) (lf 882780299661443080) (lf 20669964324) (lf 20669964324)) (node (lf 15101313184) (lf 999895880608448560) (lf 15101313184) (lf 15101313184)) (lf 105562176487476)) (node (node (lf 48929945329673) (lf 1035944469373550644) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 7305604288900155785236) (lf 4765294659) (lf 4765294659)) (lf 2039992) (lf 837755302798655512)) (node (node (lf 53330676293649) (lf 128656283041864) (lf 53330676293649) (lf 53330676293649)) (node (lf 129207314784459) (lf 7453367393773962166294) (lf 129207314784459) (lf 129207314784459)) (lf 3506485) (lf 128653061816344)))) (node (node (node (node (lf 548875) (lf 102265050791964) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 9127526408) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 7453232287984164061210) (lf 6376005711) (lf 6376005711)) (lf 3342663)) (node (node (lf 1155211) (lf 14631256104) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 5903651732698609958920) (lf 97318390292621) (lf 97318390292621)) (node (lf 122059885166742) (lf 891802892078989348) (lf 122059885166742) (lf 122059885166742)) (lf 774704900767711243)) (node (node (lf 10403094675) (lf 8265096202707324796972) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 6125012663782550487052) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407277777095) (lf 127556502880324) (lf 131407277777095) (lf 131407277777095)) (lf 105565599039499)) (node (node (lf 6862900449933387776138) (lf 900825491073204288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289283) (lf 7231871355800711905300) (lf 117111747289283) (lf 117111747289283)) (lf 3244301) (lf 8264916047727113371672))) (node (node (node (lf 1335443) (lf 119859250954268) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 12349390886) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 909811793030365210) (lf 16040714439) (lf 16040714439)) (lf 3424613)) (node (node (lf 139275) (lf 119860458258472) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 7674584199774221926408) (lf 11879702695) (lf 11879702695)) (node (lf 122060489179290) (lf 8781442903887011250214) (lf 122060489179290) (lf 122060489179290)) (lf 105562176487464)) (node (node (lf 117108525670547) (lf 1008906378532012084) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581229) (lf 7305658327697637818380) (lf 1581229) (lf 1581229)) (lf 129207851638955) (lf 1035933474257109003)) (node (node (lf 88521223348365) (lf 119860996030548) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 1044949472692011028) (lf 1646665) (lf 1646665)) (lf 3391773) (lf 7822239225953552613400))) (node (node (node (lf 13221568645) (lf 1117012564825276444) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 5534653800828964536328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1008921229322190992) (lf 936849888300892192) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3252619)) (node (node (lf 1433735) (lf 819749693805723692) (lf 1433735) (lf 1433735)) (node (lf 3288670225) (lf 792708307113869320) (lf 3288670225) (lf 3288670225)) (node (lf 1826975) (lf 891813893100847152) (lf 1826975) (lf 1826975)) (lf 94567060111404)) (node (node (lf 12282159251) (lf 128655745876020) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 5682272796012252938260) (lf 175926223028256) (lf 175926223028256)) (lf 202317522141232) (lf 136354072559627)) (node (node (lf 14966595743) (lf 1117012567241195584) (lf 14966595743) (lf 14966595743)) (node (lf 128106595147913) (lf 7305658333195195957270) (lf 128106595147913) (lf 128106595147913)) (lf 3522857) (lf 981901277200547864))) (node (node (node (lf 40134926082057) (lf 128654403534888) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 6493920521460625080328) (lf 129205167055019) (lf 129205167055019)) (node (lf 186922681532436) (lf 1044926384021225508) (lf 186922681532436) (lf 186922681532436)) (lf 83571943833624)) (node (node (lf 5436219409) (lf 954865387127341100) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1044943974328483848) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 108863999901766) (lf 15504007363) (lf 15504007363)) (lf 14630158347)) (node (node (lf 101715094462613) (lf 14630551604) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161584323) (lf 6125039689778361270292) (lf 14161584323) (lf 14161584323)) (lf 1949886) (lf 8486204919017992585240)) (node (node (lf 123705863954585) (lf 119860995326036) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634058124478159274122) (lf 8191246163922941165590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3277119) (lf 85765396955164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888547082268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 114358605185036) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 7231889373497756303386) (lf 7449731147) (lf 7449731147)) (lf 3244369)) (node (node (lf 1155085) (lf 136351925076008) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 6051252706886319079432) (lf 11611185293) (lf 11611185293)) (node (lf 66526426865737) (lf 1044949473765752868) (lf 66526426865737) (lf 66526426865737)) (lf 954848891969896476)) (node (node (lf 12013723795) (lf 9150539918246993887276) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 7453178237092054122508) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407143526567) (lf 999910174259609674) (lf 131407143526567) (lf 131407143526567)) (lf 126456320278539)) (node (node (lf 1286173) (lf 1035933479894564928) (lf 1286173) (lf 1286173)) (node (lf 954875284611965122) (lf 7305703368091958116372) (lf 954875284611965122) (lf 954875284611965122)) (lf 3260687) (lf 819738698689445912))) (node (node (node (lf 872488965) (lf 8486367050803601473564) (lf 872488965) (lf 872488965)) (node (lf 11544076450) (lf 12349472816) (lf 11544076450) (lf 11544076450)) (node (lf 5436448841) (lf 6493992592248802672672) (lf 5436448841) (lf 5436448841)) (lf 3359079)) (node (node (lf 253963) (lf 1008922871206674472) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 828753600028393480) (lf 12819226795) (lf 12819226795)) (node (lf 15101321435) (lf 855775194571587622) (lf 15101321435) (lf 15101321435)) (lf 116557292929064)) (node (node (lf 7822122132367603810436) (lf 112162668904500) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1432179319744348190) (lf 828759097855049740) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 129207784521898) (lf 119860189790219)) (node (node (lf 720662262378037388) (lf 123159933567072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852103) (lf 6272586621870053474326) (lf 48933703852103) (lf 48933703852103)) (lf 3211553) (lf 954865385785163800))) (node (node (node (lf 13221666949) (lf 128653330251804) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 6493884492663606050824) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 7674737335355692335136) (lf 14698586323) (lf 14698586323)) (lf 3473785)) (node (node (lf 1695919) (lf 918828887084269612) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 891813890416492552) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332689952801) (lf 7305793455477668479024) (lf 53332689952801) (lf 53332689952801)) (lf 1008900883591462956)) (node (node (lf 18143619768341) (lf 128656282812468) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575609) (lf 6493929535256949604372) (lf 12953575609) (lf 12953575609)) (lf 1728691) (lf 1035951068658057312)) (node (node (lf 12819095703) (lf 1116998268758032448) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035209) (lf 7231916392896497319958) (lf 128107132035209) (lf 128107132035209)) (lf 3260715) (lf 1053958871238475800))) (node (node (node (lf 79791760605869319544422404) (lf 105557411659816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 7305577260705321746440) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295908500) (lf 1044928583044513828) (lf 14295908500) (lf 14295908500)) (lf 864774700399067160)) (node (node (lf 14026940557) (lf 1116994973712973868) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 1044949471886704648) (lf 105015777091763) (lf 105015777091763)) (node (lf 1053968771877191842) (lf 127557308973136) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 6711312395)) (node (node (lf 101715631349909) (lf 1035951066443415604) (lf 101715631349909) (lf 101715631349909)) (node (lf 15235342531) (lf 7674566191972782178324) (lf 15235342531) (lf 15235342531)) (lf 3195139) (lf 102264782258200)) (node (node (lf 123705863905425) (lf 1035944469373681748) (lf 123705863905425) (lf 123705863905425)) (node (lf 42336231399437) (lf 127553415872534) (lf 42336231399437) (lf 42336231399437)) (lf 3408193) (lf 1008892084880736284)))) (node (node (node (node (lf 1335429) (lf 1035913683047710748) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 114359276273686) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 765696604954247194) (lf 14027448523) (lf 14027448523)) (lf 3277145)) (node (node (lf 81000834017446539126980612) (lf 105559827677224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 7305631303900850290696) (lf 3288719399) (lf 3288719399)) (node (lf 53332287234073) (lf 7674611237864660615206) (lf 53332287234073) (lf 53332287234073)) (lf 94560953106443)) (node (node (lf 7748434236364146507923) (lf 1117012565899018284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 6051252709085342334988) (lf 136352328261784) (lf 136352328261784)) (lf 136904835915977) (lf 900825487650652224)) (node (node (lf 18143888187405) (lf 119860190724168) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284611965060) (lf 7305793440084505690132) (lf 954875284611965060) (lf 954875284611965060)) (lf 3227927) (lf 918817891967991832))) (node (node (node (lf 1409392645) (lf 981894680399118364) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 11811881008) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 6494001599448057430048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 14630551592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 8191102041038283653128) (lf 16040583343) (lf 16040583343)) (node (lf 15101321375) (lf 936839987864404006) (lf 15101321375) (lf 15101321375)) (lf 123154362794024)) (node (node (lf 954848893111279748) (lf 12483067956) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953575583) (lf 101164465717260) (lf 12953575583) (lf 12953575583)) (lf 16040943823) (lf 119860995612756)) (node (node (lf 6375612447) (lf 15704997988) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 720658409657204758) (lf 44535120437257) (lf 44535120437257)) (lf 3195173) (lf 1116994972370796568))) (node (node (node (lf 188423) (lf 102266124468264) (lf 188423) (lf 188423)) (node (lf 1333091880732508196) (lf 7674476113383164837896) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728707) (lf 1044949473497317408) (lf 1728707) (lf 1728707)) (lf 3219847)) (node (node (lf 2214731789) (lf 94564711301164) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 855758701897170952) (lf 12282388627) (lf 12282388627)) (node (lf 12986944728738332016672) (lf 7674755358550294872112) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 1035922479140667403)) (node (node (lf 48930482233367) (lf 112156897542196) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526433) (lf 6051225691885624573972) (lf 12953526433) (lf 12953526433)) (lf 3080313) (lf 136348770959460)) (node (node (lf 35736342732825) (lf 1035947774485250120) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044949476249731208) (lf 8781442895090918227990) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3506477) (lf 1117012564556840984))) (node (node (node (lf 900799099506311300) (lf 123151745187880) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 6051207670890045292552) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005383) (lf 7305703376888051138596) (lf 14967005383) (lf 14967005383)) (lf 119856969080856)) (node (node (lf 11879587985) (lf 864785693166534700) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 6124985642184786214924) (lf 105015777091735) (lf 105015777091735)) (node (lf 195719848296484) (lf 936853182003937342) (lf 195719848296484) (lf 195719848296484)) (lf 15704580148)) (node (node (lf 720660063086346376) (lf 15704293428) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 46734412161093) (lf 6493992585651732906004) (lf 46734412161093) (lf 46734412161093)) (lf 3482023) (lf 128653061324824)) (node (node (lf 8264866511433774596240) (lf 1117015867520909408) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 114912724082829) (lf 7231844337501482516506) (lf 114912724082829) (lf 114912724082829)) (lf 3522881) (lf 774704901304713244))))) (node (node (node (node (node (lf 286725) (lf 774704904525938716) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1117015860944076896) (lf 2617548835) (lf 2617548835)) (node (lf 112713499443340) (lf 7305649328194964455450) (lf 112713499443340) (lf 112713499443340)) (lf 3211591)) (node (node (lf 221195) (lf 109963645616168) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 7674521149379438624776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14899888278) (lf 7305766427282834440228) (lf 14899888278) (lf 14899888278)) (lf 85764591550475)) (node (node (lf 1812111379) (lf 9150485875051465343020) (lf 1812111379) (lf 1812111379)) (node (lf 855785096552431766) (lf 7453160222693544607756) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 196819494158374) (lf 936856480538820676) (lf 196819494158374) (lf 196819494158374)) (lf 954863185621057590)) (node (node (lf 10404098780955983101962) (lf 864791190724673590) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97926681079912863791333380) (lf 738671708655091732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3293449) (lf 7379472332187444281368))) (node (node (node (lf 1204363) (lf 900822190525055004) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 96768029491236) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972619) (lf 7305793443383040573466) (lf 14966972619) (lf 14966972619)) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 109957874253864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 6493992579054663139336) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066907) (lf 7674638259462424887334) (lf 122610245066907) (lf 122610245066907)) (lf 100064618266664)) (node (node (lf 46732801187861) (lf 1116987273641754668) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581243) (lf 720652912099065868) (lf 1581243) (lf 1581243)) (lf 131407411962059) (lf 105562176782400)) (node (node (lf 88521223397525) (lf 1117002671233892424) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503794375) (lf 8191246162823429537812) (lf 15503794375) (lf 15503794375)) (lf 3244315) (lf 1035911484024455192))) (node (node (node (lf 9463472261) (lf 8486457122796149047324) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 13959364688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085524113) (lf 7674638256163890004000) (lf 123709085524113) (lf 123709085524113)) (lf 3482023)) (node (node (lf 1433739) (lf 15704293416) (lf 1433739) (lf 1433739)) (node (lf 4362477613) (lf 7231916385199915925512) (lf 4362477613) (lf 4362477613)) (node (lf 14967070927) (lf 7674737340853250474026) (lf 14967070927) (lf 14967070927)) (lf 126450682626059)) (node (node (lf 10256632915856673923078) (lf 1008911876090232884) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1581121) (lf 8191246158425383026700) (lf 1581121) (lf 1581121)) (lf 7449747505) (lf 1117009264881107028)) (node (node (lf 6375858207) (lf 954868680830386240) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614661) (lf 7674584207470803320854) (lf 114912455614661) (lf 114912455614661)) (lf 3309863) (lf 8265042148516679974936))) (node (node (node (lf 1368199) (lf 119858310512680) (lf 1368199) (lf 1368199)) (node (lf 1342097980609806346) (lf 6051198663690790535176) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 186922882998340) (lf 7305658340891777351716) (lf 186922882998340) (lf 186922882998340)) (lf 702645113813434392)) (node (node (lf 5435957257) (lf 8264961094718503436332) (lf 5435957257) (lf 5435957257)) (node (lf 20669964308) (lf 1044942874816839688) (lf 20669964308) (lf 20669964308)) (node (lf 123709957996704) (lf 127555160703024) (lf 123709957996704) (lf 123709957996704)) (lf 105557411659787)) (node (node (lf 48930482233353) (lf 128657088217140) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033746499) (lf 7674539170375017906196) (lf 5033746499) (lf 5033746499)) (lf 16712007864) (lf 7379400274593406222360)) (node (node (lf 87045020344130017658339344) (lf 1117002666804543560) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8043708269824413548682) (lf 7674728322658879438870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3522869) (lf 1116976278525476888)))) (node (node (node (node (lf 286739) (lf 864776894657495068) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 81373255860236) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 7674593216869081333786) (lf 7449747535) (lf 7449747535)) (lf 3408201)) (node (node (lf 1269899) (lf 123157785346088) (lf 1269899) (lf 1269899)) (node (lf 11879686309) (lf 6125012661583527231496) (lf 11879686309) (lf 11879686309)) (node (lf 53332287332425) (lf 8781541981979301953572) (lf 53332287332425) (lf 53332287332425)) (lf 85770967089180)) (node (node (lf 12013707411) (lf 954857685714108460) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 6272586616372495335436) (lf 136901614297241) (lf 136901614297241)) (node (lf 131407277777063) (lf 936857580050448454) (lf 131407277777063) (lf 131407277777063)) (lf 109963646165064)) (node (node (lf 8043492070650799079562) (lf 954868686601748544) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 7674593213570546450452) (lf 117111747322053) (lf 117111747322053)) (lf 3162383) (lf 774702705502683160))) (node (node (node (lf 1597587) (lf 1008908581582143516) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 114360350015526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040845519) (lf 8191264180520473935898) (lf 16040845519) (lf 16040845519)) (lf 3457381)) (node (node (lf 253969) (lf 1008918473160097832) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 738665111585325064) (lf 12819243183) (lf 12819243183)) (node (lf 120410617757850) (lf 936849888703545382) (lf 120410617757850) (lf 120410617757850)) (lf 105557411561483)) (node (node (lf 117108525703317) (lf 100062269456436) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581213) (lf 7674593209172499939340) (lf 1581213) (lf 1581213)) (lf 130857656139978) (lf 1116998268757737483)) (node (node (lf 10805813397) (lf 1008922877246570580) (lf 10805813397) (lf 10805813397)) (node (lf 44535120453701) (lf 999880487445659668) (lf 44535120453701) (lf 44535120453701)) (lf 3440925) (lf 864793393237590040))) (node (node (node (lf 10000375941) (lf 1008892085149630492) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 5682227753418909384712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322158224) (lf 101165807894560) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3408249)) (node (node (lf 1695879) (lf 102266124533804) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1044931879700398088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843297) (lf 936849889374634032) (lf 1843297) (lf 1843297)) (lf 94561490010123)) (node (node (lf 12282224791) (lf 954873077803057204) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047604256) (lf 5903633724897170210836) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 24696717360) (lf 136354072715384)) (node (node (lf 10671579287) (lf 1008911876358930496) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035269) (lf 7674593214670058078230) (lf 128107132035269) (lf 128107132035269)) (lf 3162411) (lf 8265096191712208519192))) (node (node (node (lf 79790579942186610048679940) (lf 1116987273641295912) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 828743704423596040) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531272257522401300) (lf 6494019616045590200356) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 83572212269080)) (node (node (lf 9731940489) (lf 119859251085356) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 7674755336560062316552) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007331) (lf 127556637884486) (lf 15504007331) (lf 15504007331)) (lf 14630871092)) (node (node (lf 88520954929289) (lf 15705260084) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235326147) (lf 828750302298767380) (lf 15235326147) (lf 15235326147)) (lf 1818814) (lf 9150287705672744402968)) (node (node (lf 123708011454623) (lf 1117012568583372884) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679437) (lf 7674755344256643710998) (lf 1679437) (lf 1679437)) (lf 3309887) (lf 918820090991149084)))) (node (node (node (node (lf 1106053) (lf 119857236836380) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 107762072190996) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 7305676349792728727578) (lf 6375989319) (lf 6375989319)) (lf 3391829)) (node (node (lf 42334217805837) (lf 954868679756480552) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 6125039683181291503624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972287513) (lf 8781587017975575740452) (lf 48933972287513) (lf 48933972287513)) (lf 1008892087498440732)) (node (node (lf 14161207443) (lf 1008926174841929772) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780440) (lf 7674539165976971395084) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 127008828350631) (lf 999913472794493008) (lf 127008828350631) (lf 127008828350631)) (lf 15704998023)) (node (node (lf 18143888236565) (lf 1116998273187381312) (lf 18143888236565) (lf 18143888236565)) (node (lf 7822338331541218279556) (lf 7674638249566820237332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3195157) (lf 102264782356504))) (node (node (node (lf 1409359877) (lf 9150449837458353291292) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 107763951239216) (lf 94569074278532) (lf 94569074278532)) (node (lf 6510223437) (lf 7674584212968361459744) (lf 6510223437) (lf 6510223437)) (lf 3408231)) (node (node (lf 385035) (lf 116554944118824) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 7305658325498614562824) (lf 16040452267) (lf 16040452267)) (node (lf 15101321435) (lf 7674737338654227218470) (lf 15101321435) (lf 15101321435)) (lf 116553870016523)) (node (node (lf 954848893111279762) (lf 116560715481140) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953575611) (lf 7305703363693911605260) (lf 12953575611) (lf 12953575611)) (lf 1957999) (lf 1008916276754251848)) (node (node (lf 2214846491) (lf 14631256164) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 7305604289999667413014) (lf 44535120453641) (lf 44535120453641)) (lf 3244321) (lf 119859250921496))) (node (node (node (lf 13221798021) (lf 1116978477548732444) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 828739306377019400) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 891800693055733792) (lf 14295916739) (lf 14295916739)) (lf 3506553)) (node (node (lf 7600842271574581133446) (lf 954857684640104492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 936849886690279432) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287299617) (lf 882802289893998640) (lf 53332287299617) (lf 53332287299617)) (lf 1008900880973791243)) (node (node (lf 13745439023113) (lf 954875276826345524) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 828744804740546580) (lf 106115691389105) (lf 106115691389105)) (lf 15168323762) (lf 1035951066443415563)) (node (node (lf 14966579351) (lf 8265096218100487585864) (lf 14966579351) (lf 14966579351)) (node (lf 936859236700815496) (lf 7305703369191469744150) (lf 936859236700815496) (lf 936859236700815496)) (lf 3391789) (lf 9150539907251877609496))) (node (node (node (lf 79791760605869320014209030) (lf 112155286732840) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 7674512142180183867400) (lf 1417261) (lf 1417261)) (node (lf 117112082825364) (lf 828759099465662500) (lf 117112082825364) (lf 117112082825364)) (lf 900803497418096664)) (node (node (lf 10805715081) (lf 7822284272944942678060) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 999873890375893000) (lf 101717107957927) (lf 101717107957927)) (node (lf 23891583044) (lf 15570763864) (lf 23891583044) (lf 23891583044)) (lf 126452897726516)) (node (node (lf 101715094446217) (lf 128657893621812) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161633475) (lf 720657310145576980) (lf 14161633475) (lf 14161633475)) (lf 3252619) (lf 864774695634141208)) (node (node (lf 123708011454617) (lf 128657088348244) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535388872717) (lf 6051252716781923729434) (lf 44535388872717) (lf 44535388872717)) (lf 3440961) (lf 85768618180636)))) (node (node (node (node (lf 1597573) (lf 128653329858588) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 93468823470106) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448519) (lf 8191120065332397817882) (lf 14027448519) (lf 14027448519)) (lf 3318163)) (node (node (lf 112710479126669) (lf 1116998268757737512) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 7674566185375712411656) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769369) (lf 828759099599880230) (lf 66526963769369) (lf 66526963769369)) (lf 94567328481320)) (node (node (lf 1220629) (lf 1008900881242652716) (lf 1220629) (lf 1220629)) (node (lf 12819325083) (lf 6125039685380314759180) (lf 12819325083) (lf 12819325083)) (lf 136355080093896) (lf 119859653435456)) (node (node (lf 1279039888305635348) (lf 1008916280176803912) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 7674728321559367811092) (lf 1630279) (lf 1630279)) (lf 3277079) (lf 954846689523826712))) (node (node (node (lf 2483134469) (lf 900805694092541980) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 15570698288) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085573325) (lf 7305658338692754096160) (lf 123709085573325) (lf 123709085573325)) (lf 3375473)) (node (node (lf 1187975) (lf 126458467762216) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1044926382142177288) (lf 1450033) (lf 1450033)) (node (lf 15101321423) (lf 999890383050309670) (lf 15101321423) (lf 15101321423)) (lf 123151745089547)) (node (node (lf 1237015) (lf 15704997940) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 7305766414088694906892) (lf 12819325111) (lf 12819325111)) (lf 16040943791) (lf 1008922873824018516)) (node (node (lf 2080595991) (lf 136351925076068) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 1044923084546768918) (lf 48933166948361) (lf 48933166948361)) (lf 3227941) (lf 981890282084106264))) (node (node (node (lf 319495) (lf 864785690750451752) (lf 319495) (lf 319495)) (node (lf 1333088032240467976) (lf 630578720528236552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728659) (lf 127554086961184) (lf 1728659) (lf 1728659)) (lf 3416479)) (node (node (lf 3288473613) (lf 1035922479140732972) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 7305793433487435923464) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401054597152) (lf 936845485422542896) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 1116987273641295883)) (node (node (lf 48929945346057) (lf 119860995194932) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460897) (lf 6125012668180596998164) (lf 12953460897) (lf 12953460897)) (lf 25233924184) (lf 6346382606463792283672)) (node (node (lf 53328528777241) (lf 128657491820616) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 891813891356016662) (lf 1663051) (lf 1663051)) (lf 3391797) (lf 1008889886126374936))) (node (node (node (lf 900803497552822404) (lf 6711312424) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 6124994647185017716744) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967005335) (lf 7674638258362913259556) (lf 14967005335) (lf 14967005335)) (lf 1008889888475185176)) (node (node (lf 14027071633) (lf 9150449846254446313516) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 7305577262904345001996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892455) (lf 127556100227134) (lf 1892455) (lf 1892455)) (lf 15703900171)) (node (node (lf 828746454143238280) (lf 136347495727156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55530505183301) (lf 7010501419716539875348) (lf 55530505183301) (lf 55530505183301)) (lf 3178761) (lf 774702702281457688)) (node (node (lf 8265006124671624773784) (lf 15705260132) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 112713566560397) (lf 7305631313796454940698) (lf 112713566560397) (lf 112713566560397)) (lf 3547567) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 548869) (lf 1053936881274028060) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 81372987424776) (lf 2885984291) (lf 2885984291)) (node (lf 114362968211596) (lf 7453223280784909303834) (lf 114362968211596) (lf 114362968211596)) (lf 3227975)) (node (node (lf 352267) (lf 112162668904488) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 675614716802023432) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14094483606) (lf 7674701308757696561188) (lf 14094483606) (lf 14094483606)) (lf 85771235426332)) (node (node (lf 1812127763) (lf 7822338316140471222316) (lf 1812127763) (lf 1812127763)) (node (lf 855784546461073558) (lf 7674521151578461880332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 128108608643271) (lf 1044949475913236548) (lf 128108608643271) (lf 128108608643271)) (lf 1008906381149601846)) (node (node (lf 10404098780955983101962) (lf 981894682143948854) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97926681115941660810297348) (lf 6494001592850987663380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3178765) (lf 7822194189957278826520))) (node (node (node (lf 1335435) (lf 918836589034569756) (lf 1335435) (lf 1335435)) (node (lf 55528088969221) (lf 15570599972) (lf 55528088969221) (lf 55528088969221)) (node (lf 16040714443) (lf 7674737332057157451802) (lf 16040714443) (lf 16040714443)) (lf 3375461)) (node (node (lf 7527046286980976582794) (lf 128656282812456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 828752500516749320) (lf 7449600047) (lf 7449600047)) (node (lf 122060489244874) (lf 792724799788285990) (lf 122060489244874) (lf 122060489244874)) (lf 12483354664)) (node (node (lf 83418980732527781374738436) (lf 864791188308672564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532077) (lf 7305649320498383061004) (lf 1532077) (lf 1532077)) (lf 131407411962027) (lf 105559827677195)) (node (node (lf 10805813403) (lf 954875283671515212) (lf 10805813403) (lf 10805813403)) (node (lf 15503843527) (lf 936830092259754004) (lf 15503843527) (lf 15503843527)) (lf 3277083) (lf 128653061423128))) (node (node (node (lf 10000343173) (lf 9150539909450900865052) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1900632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1008921229322191048) (lf 1044931881311010848) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3506545)) (node (node (lf 1695883) (lf 136347495727144) (lf 1695883) (lf 1695883)) (node (lf 35737416572945) (lf 7305703361494888349704) (lf 35737416572945) (lf 35737416572945)) (node (lf 14967070879) (lf 127554758049834) (lf 14967070879) (lf 14967070879)) (lf 136348502523944)) (node (node (lf 10256632915856606773254) (lf 105559827677236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356162593) (lf 999876089399148556) (lf 35738356162593) (lf 35738356162593)) (lf 24696963152) (lf 126458467762187)) (node (node (lf 10805829783) (lf 1008926176184107072) (lf 10805829783) (lf 10805829783)) (node (lf 128106595147973) (lf 738672808166719510) (lf 128106595147973) (lf 128106595147973)) (lf 3408169) (lf 900803495069286424))) (node (node (node (lf 1630343) (lf 1008900880973791272) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 6124985639985762959368) (lf 129204361732267) (lf 129204361732267)) (node (lf 186922882998292) (lf 7674593222366639472676) (lf 186922882998292) (lf 186922882998292)) (lf 83571943735320)) (node (node (lf 3288604689) (lf 819749696892747820) (lf 3288604689) (lf 3288604689)) (node (lf 169328347742228) (lf 7674737322161552801800) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101198496) (lf 107764488273988) (lf 15101198496) (lf 15101198496)) (lf 109960223064116)) (node (node (lf 88520954929301) (lf 1117009263874179124) (lf 88520954929301) (lf 88520954929301)) (node (lf 13356277955) (lf 693635712381304852) (lf 13356277955) (lf 13356277955)) (lf 16040845503) (lf 981870490874511384)) (node (node (lf 87046200935750735069642768) (lf 954875277900152908) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634004080183119200394) (lf 7674737329858134196246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3359031) (lf 1117021360649863192)))) (node (node (node (node (lf 548883) (lf 900805692213329948) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 93467883945996) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 6494019610548032061466) (lf 5302214727) (lf 5302214727)) (lf 3391821)) (node (node (lf 1400971) (lf 12483067944) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 6272586614173472079880) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 936838888352776228) (lf 66526963769429) (lf 66526963769429)) (lf 85765396856843)) (node (node (lf 14161191059) (lf 8486457131592242069548) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 7231817308207136849932) (lf 136902151184537) (lf 136902151184537)) (node (lf 128108608413863) (lf 1044949476047454278) (lf 128108608413863) (lf 128108608413863)) (lf 14631256203)) (node (node (lf 8043618172539944263818) (lf 119859653853248) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111478853765) (lf 747678907909849108) (lf 117111478853765) (lf 117111478853765)) (lf 3211535) (lf 8486276976612030644248))) (node (node (node (lf 1597603) (lf 102265051185180) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 11140792358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 127553684307994) (lf 1712209) (lf 1712209)) (lf 3506533)) (node (node (lf 385041) (lf 112156897542184) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 1044925282630533128) (lf 16040468655) (lf 16040468655)) (node (lf 999919527894007962) (lf 101166210547750) (lf 999919527894007962) (lf 999919527894007962)) (lf 109960223064104)) (node (node (lf 117108257235077) (lf 105565599039540) (lf 117108257235077) (lf 117108257235077)) (node (lf 1417373) (lf 7453250294686092181516) (lf 1417373) (lf 1417373)) (lf 130857656139946) (lf 954873081225707592)) (node (node (lf 10805813389) (lf 116560715612244) (lf 10805813389) (lf 10805813389)) (node (lf 48933166964805) (lf 127553281654804) (lf 48933166964805) (lf 48933166964805)) (lf 3473693) (lf 900822190256619544))) (node (node (node (lf 13221601413) (lf 9150593952646429409308) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 5903588682303826657288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229187940496) (lf 7674701306558673305632) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3424633)) (node (node (lf 1433759) (lf 864785690750517292) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 8781442887394336833544) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690018385) (lf 1071957878195994672) (lf 53332690018385) (lf 53332690018385)) (lf 864785690750451723)) (node (node (lf 6715326495144419672198) (lf 119860189790260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047604256) (lf 6051207677487115059220) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1859795) (lf 123154362826848)) (node (node (lf 12819095707) (lf 9150593972437638709312) (lf 12819095707) (lf 12819095707)) (node (lf 114912455598217) (lf 747680007421476886) (lf 114912455598217) (lf 114912455598217)) (lf 3195179) (lf 954846690597830680))) (node (node (node (lf 79791760533807327459983364) (lf 100059182432296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 7010429355525432049672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 7010528450110397169700) (lf 117112149942421) (lf 117112149942421)) (lf 819738704125280280)) (node (node (lf 10805715085) (lf 102266124927020) (lf 10805715085) (lf 10805715085)) (node (lf 170428463505446) (lf 909801897425715208) (lf 170428463505446) (lf 170428463505446)) (node (lf 15772442819) (lf 111063023157322) (lf 15772442819) (lf 15772442819)) (lf 123154362794036)) (node (node (lf 101715631349911) (lf 136354072559668) (lf 101715631349911) (lf 101715631349911)) (node (lf 13624729795) (lf 7231844334202947633172) (lf 13624729795) (lf 13624729795)) (lf 15973728446) (lf 774702701744554008)) (node (node (lf 123705863938201) (lf 1008922871475208276) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921925) (lf 936831191771381782) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 954848888546983964)))) (node (node (node (node (lf 1138821) (lf 1008892084880834588) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 114359142055956) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 7453250302382673575962) (lf 7449731143) (lf 7449731143)) (lf 3490133)) (node (node (lf 80999653353768227677749252) (lf 119859652853800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 6493974564656153624584) (lf 1433647) (lf 1433647)) (node (lf 66526426865689) (lf 999889283538681892) (lf 66526426865689) (lf 66526426865689)) (lf 1035913683047514123)) (node (node (lf 12013756563) (lf 119858310971436) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 693631314334793740) (lf 136351858475160) (lf 136351858475160)) (node (lf 131407143297191) (lf 127557308186704) (lf 131407143297191) (lf 131407143297191)) (lf 136351925198968)) (node (node (lf 18143888236557) (lf 918844287629230152) (lf 18143888236557) (lf 18143888236557)) (node (lf 918844288368394372) (lf 792714904183635988) (lf 918844288368394372) (lf 918844288368394372)) (lf 3162391) (lf 864774695634239512))) (node (node (node (lf 2483101701) (lf 7527172387765978988572) (lf 2483101701) (lf 2483101701)) (node (lf 11074289796) (lf 108863462883376) (lf 11074289796) (lf 11074289796)) (node (lf 6510223433) (lf 738678305724858400) (lf 6510223433) (lf 6510223433)) (lf 3424615)) (node (node (lf 647179) (lf 128657088217128) (lf 647179) (lf 647179)) (node (lf 12819226791) (lf 7674593206973476683784) (lf 12819226791) (lf 12819226791)) (node (lf 15101321423) (lf 891803991590617126) (lf 15101321423) (lf 15101321423)) (lf 116557561364520)) (node (node (lf 954846693886673028) (lf 14631256116) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575607) (lf 1044931879968833548) (lf 12953575607) (lf 12953575607)) (lf 7449927759) (lf 109960223293512)) (node (node (lf 2214846487) (lf 136354073100408) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 828750302432985110) (lf 48933166964745) (lf 48933166964745)) (lf 3277089) (lf 102264782749720))) (node (node (node (lf 1105927) (lf 94561490010152) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 7231754255613330292744) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 7674755349754201849888) (lf 14295916691) (lf 14295916691)) (lf 3539321)) (node (node (lf 1187857) (lf 119858310578220) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 101164197281800) (lf 12550856883) (lf 12550856883)) (node (lf 1585320401457315920) (lf 7674737344151785357360) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1008900883859898412)) (node (node (lf 48929945346069) (lf 119860458258484) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389089) (lf 7305586274501646270484) (lf 106115691389089) (lf 106115691389089)) (lf 2039929) (lf 1117015861950873696)) (node (node (lf 14966841503) (lf 954873078876897352) (lf 14966841503) (lf 14966841503)) (node (lf 8560226109437932765320) (lf 7674638250666331865110) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3440941) (lf 1008926173499752472))) (node (node (node (lf 684626317392527492) (lf 116553870114856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 666607517547266056) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112082825364) (lf 7010555471708161441828) (lf 117112082825364) (lf 117112082825364)) (lf 918817895927611416)) (node (node (lf 11879456905) (lf 981890283426283564) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 127552476348424) (lf 101717107957911) (lf 101717107957911)) (node (lf 23891583012) (lf 7674737351848366751806) (lf 23891583012) (lf 23891583012)) (lf 126450682724363)) (node (node (lf 101715631349897) (lf 1117015860944044084) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235375299) (lf 6125057704176870785044) (lf 15235375299) (lf 15235375299)) (lf 3318163) (lf 954846689523728408)) (node (node (lf 123708011454609) (lf 1117009263874310228) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495239061920104516) (lf 6125039693076896153626) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3473729) (lf 1035913683047612444)))) (node (node (node (node (lf 1204359) (lf 1116978477548339228) (lf 1204359) (lf 1204359)) (node (lf 24741763391493) (lf 96767761055776) (lf 24741763391493) (lf 24741763391493)) (node (lf 14966989007) (lf 7305703371390492999706) (lf 14966989007) (lf 14966989007)) (lf 3408225)) (node (node (lf 112711552966797) (lf 918844280247222312) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 720650713075810312) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 7010555472807673069606) (lf 66526426767385) (lf 66526426767385)) (lf 9060122664)) (node (node (lf 29139004497941) (lf 1053965469650518060) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550758555) (lf 7231844329804901122060) (lf 12550758555) (lf 12550758555)) (lf 16644907238) (lf 119859653468224)) (node (node (lf 1279039888305635340) (lf 109963645845576) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027628456416746422278) (lf 882786896731209748) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3293463) (lf 119856968400920))) (node (node (node (lf 4630618117) (lf 918820092602056732) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 13960151120) (lf 30239724199971) (lf 30239724199971)) (node (lf 123709085573321) (lf 7674593220167616217120) (lf 123709085573321) (lf 123709085573321)) (lf 3408241)) (node (node (lf 1302673) (lf 15705260072) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 765686709349597192) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101321375) (lf 127554489614374) (lf 15101321375) (lf 15101321375)) (lf 9060515880)) (node (node (lf 84022336846697872777953286) (lf 136351925076020) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 7453376395475658784780) (lf 12819292335) (lf 12819292335)) (lf 16040911055) (lf 116557293060180)) (node (node (lf 4228112411) (lf 981894682815037504) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 6125057705276382412822) (lf 48933703852041) (lf 48933703852041)) (lf 3162407) (lf 864774698050256920))) (node (node (node (lf 581639) (lf 900814488306286632) (lf 581639) (lf 581639)) (node (lf 1333091880732491784) (lf 5534689829625983565832) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569875) (lf 1071984265401319456) (lf 14698569875) (lf 14698569875)) (lf 3383707)) (node (node (lf 5435957261) (lf 1116987273641361452) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 7453367386077380771848) (lf 12550824083) (lf 12550824083)) (node (lf 123710025113761) (lf 8191291214212866113584) (lf 123710025113761) (lf 123710025113761)) (lf 100064618266676)) (node (node (lf 18143619751945) (lf 1008922871206674484) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 6272586620770541846548) (lf 106115288670369) (lf 106115288670369)) (lf 25233924184) (lf 702645108243398680)) (node (node (lf 53330676293661) (lf 1117012567778066504) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410416455883) (lf 936849887629803542) (lf 120410416455883) (lf 120410416455883)) (lf 3424565) (lf 1053965468308340760))) (node (node (node (lf 900803498022609030) (lf 136347495333928) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11068262641749675245580) (lf 6493929528659879837704) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14161600663) (lf 792723700276658212) (lf 14161600663) (lf 14161600663)) (lf 83571944226840)) (node (node (lf 14027202705) (lf 7822320301741961707564) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 666609716570521612) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029808136231) (lf 7674737355146901635140) (lf 61029808136231) (lf 61029808136231)) (lf 15704612916)) (node (node (lf 828750302635278472) (lf 128658296324148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 55531042054213) (lf 7231862348601457147924) (lf 55531042054213) (lf 55531042054213)) (lf 3211529) (lf 6715389545532692463640)) (node (node (lf 8265006124671624773776) (lf 136354072559716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724033677) (lf 7453205266386399789082) (lf 114912724033677) (lf 114912724033677)) (lf 3178821) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p18490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x704176813e9b7b116425984a69b77062c0c78119094d176627885d89b7314442aa4db7897213821b9c2f706e30dcc1b885549b6b0ab41aa8dac9b6710741d44db188a211c26d7c2050b8a16fc1204dad81fe0b4a6d5c3c7075136a625c856c9b4f04240b581309b4b07540a74d6181ee011c6b04da3855e0b426d0c1d70685367e0df81869aab11446aa4d9d86c60e7a6cdc5890b6535ce6b981e69b3300bc11b4d9785c617742f983489b2b13540f34d93805e0e5a6c7c5bb07da0e12093c463024d35860ba8d608ba3008411845c38b8617426c3c343057615a26b3c24105d60c426b2c3630741356e084814e9a7b06f40838d709a73043c2aa4d2d8b16165e2cb8d7086d70db41b585548cbf01b46ad8d648cbb0d0c15d865b897215a232cc62309ad170e2e1858c828f041c0a3465180ce34e2321c1b70c85061615081848c9703ec6964645836e363a0a0c1b7028116160db85848c7710246b346398106361a31bc3bf1a7901c602c807080db0164036407380b201ca037c05900dd01d602c807484830174120409b8106026a0c3c085030d0e8602f83a0812f020c04b439f80be0e7a1d1c05f0745091602e8244848f0174123424380ba090a0a3c05b028d050e02d8142828b016c0a2413f80b604fa04cc083013118ae21a83f68c4b194431b45e98ca217a230ec6510c55183e32e860e8bab19742ea45ab8cba16aa2dec64b0b7917f632c861c8ae319642b845fb8bfa17ea2f2c5fd0bc9172e2fe85ca8c47189431146178c4a185a308c6250c2116c631285b08c67191431c462d8c8a18b230dc65f0c65180631d861a8b6f18ec2db40138cb6004a2ddc65b0c0115ce32d85ba802715cc00945718ae2004a0f2c0e100b207922c6c05d0b193596083805b1ac934d60288d349aef03b40228d609adb01946bb426f811e09ba310c08f0c4134c607e8d3087cb02441f240a9811602a2052c08b0149092e032824a87cf02441f3424f80ca093a126c06504990946032825084db023c1364271811e09c2690c08f1a4109ce04782728753019c1d4414f80c6053a03cc06100f101fe030807e8147022c05140a181160282053c08b014d01ee030807a9a3f023468f418d811a06320c5c08d031517be0b585ee9abf018c0e3816f029d07960f2806c82cf071c03181671abd176627780308ba70ffc22442658c8a17620b6c0e31ad901de03181c702da01da0c2c087037e09940c245938b260cca2d3c1510621099613285d30b4d00160e080049b23020c06e827d007a025a6c7c10302a604fa6c6c2250c51362e1d284869a47023c691441f883e035203bc14f003201da6abc2af05a51926301857c8c0f19242fe85fb06a116461f684488b1b0a7c6ab43e981220fa205dc0bb0b1a164432c864b0afa181c0378007073d0fae04883ea9b130bb40024d878066026a6b3c059076a0e820a0c05902b205026aec0bf019e0b4230ec58d0175164e2c980ba8b8b016412a803700d916160ac80e104ae0a6c002c0590b0a18742e28241001a00146ae458580b216142cf8d668bd701640ac81448b27164c31d85ea9b0b02fc06782d28b4b165c2d2460b81a611322f7c10903a517b62f7860a8b5317b430e85a88b1f163c05d4d8381e20b320f2cd7303c936060b9831a9aff16042c54263810e098a6bec2c106a1174e31d85d29af702fc1694d7981f60b4a327c64f0be935de155824a8b93178432285c89aeb0b241a4464f8ca2193a30ac65d0c2901de07a816d00ed074e03181d305f6053a2e6c6590b99170e32585c29ae716d42c0c64b0b0135b602e82571ad935c602d81409adf0b8c6a7cd4f0ab535b601a806c8b13196c2c445cf8cb6173a6b5c591017535a632586069acf01b4001813e8b37024420d80d4844f089c05d45978c96166a113c5930b3a04fa111c6590b2d087e10f82270446236a321c05b006e03840ac806d0176190c2be4d59856e019417c824a8b7f35642df4d65837a04fa6b1c6590b7d358603080768b47196c2d146038cb2180a0c7c08d031d15d605d85910aea166c0a04d5f8212053a6aec13f00da356e2cb8d598cb215f22cac5b30cb6165211cc08f047134de0488d368aef15dc2e24239856609c2119c233003608e26abc2090481190e32c858c80fb018403e457b8af6190a1e7c04b079d064604681909aab0e342384217842a085c2aa4d538a3615826a8c1490605353e32685dd8cba17722bcc64f0af217d41a44d4d8616158a6a5c20f006117c62f885e78cbe179a1a5c1df069535262288d47825a11ca2efc5df069615e42fa4d4580a208d26a1c6510bbd13ce015802d09e509be10d82b504dd1886159826c88030f8c200444f8ab2135c32786510c41111e22380c3089d350600c802d072934a61b78d289a7f0244211836f07d534f61d98aea9a7718242cec63b0b3934e61d482118a0e1552063c0c7019a00c2107c20f0422155269bc42507d534d60b981309a67153c2424203817a03240ff41fd840602fc0fe4d3189be34be20f844c9a5b0b4c695c0cf03fd34a6048842307c9349604883691a49349e20e8067078a0d9c1d443cf80c203e41e7807a9a4b0fe420d83e49a470ad41384d21842609b2314c55b09ee1934222c65d0c5110fe21f844501a9347e08c818c88af115422b80309a3b0b142a64281858a0a0268dc23d04b5) (ReplayFast.packedGroup 6 0x1a64730c32706851c1e730872f0e0d136e22580bd0196136c33986671cbe0b4c33f82c90a9a18fc22284f704aa01945144e618cfa19d4397848d0cf1397e3338673019602f40308015004219ac16982370cfe0b241128aa49cbb032c00a80211b5a08dc63f4e4585a6329a30fc2d31595136e22580c9017a08040658061002a008411b8e4f1c8a394c26d8af1153e32741298dad1595136e03182550d761a7c64e84db1776187c0aa8e5b8bba0b9272cc331060d394e0318061178e2ab40ac8c369c8b032405e82011c9e005401082370196018c030801f1c8a394c397813705a6395472bca6502ae29ea72ac25702c62dea722c72f1c89394e06580bd00c6018400f801504aa094c397813705a6394653f815714d5393e00a801f188239343a94c4180ca018c0308ab9179e0564620444b8ac601940318061003e0054187844b177e2ae45e78e4b02aa2e3c726c72f026d392e335866700ca005401082370cfe08946344bbf80ce018c00f8015090e1cbc22c81370cf61d4e032806300c21d4c53e816316a11d4e032806102ba055c533474180ca018c0308aa302ba2efa225c5610ac60c2c187844b0e0b1c14397c06700c6114424347058e0a146c383867d0cf2123433a47078e0e125424887348e0f1cf424d872e8e0b19bc722870709221d0411e87048e0f1c1c11e87529c8b1aec24886b28897158c225806300c20c3c033801f002a121c228813714ee0cb43464ce3819a02f4725444b8ac60c2c187806700c6007c00a844b17de121c2b08451026e2e9c0aa866f0a363912225c56308960c2c18780cd017a019c031801f002a121c2b08451026e2d64671866f1c97146c2264ce380c6057c5dd835f1c0e095c34f81230d65112e06680bd089a1584185830f019a032405e801f002a008428d866f046e112c0aa81591aaa04dc5ba8b8503f61bc412a832f0d312ede12a8c7e8d0336b4671466f8cce1a043374b6d96da2edc536806300c2054c5404bb780c62db40308a9896db2db40ac815f16a92db65b68155176d327635d81e10d552b361298acc8d0308f43404693819602f4169468d8d1a1a4a631c6cb0db3087411286d885af0194031833d05ae0c1a559c06500c22acc64e825918c5392612b825518e9391e12b86669c8b19d433e867f1ba619e2721c015004208da6e9ce2f1ba5390606680bd08990c160328063066e0c12003c5830c120ed41cf800700dd38fe1b183af073d01e602280ed00f1031e06383a89be710ac1d443fd87fa0da41f244a5894a06426dcc2170495051e0de81469a4f116c1bb855489830f7c260407b81da01ea17fc4b90cb636a46ec8e131be613840b382ff08a2120c2388db91a4d38f671e8e3f0ed2048c4214e3f823e04943e74e3d8f46206409089609c77018c03081f502f51a4e3328679024a19aa346ce3b0d1a048c3494e3b8242047c37446f19c761afc10e86f09c7708ac110869e9c73377c3264e3788a2155271ac04700f91866290856088d30dfc23486191c6717941734e31866e15b2717c37f1bbd38b631f854c9c570f8c20246118c2218ba714cd4305c9389e30e864097cb0cc42b54b07812202342554b0197ca2c1c1f78b0097cb0fc41f98be49c470b842aa4df388a237ca014c44109cd005e048808b0052005c7114e25870213d2711c405080611041cc4e2185ca179432b85589c3f18b42f04e1d823e0b9270dc21d1add2be65b4819715f13866048808d096a12aa70bc46705ca179430c4e15811602345fb8b5d03362c2a709c4b909c52c560cd81951629353e6a782e4964b066459244af812202343878459098612ba109c2b104260932450c8b511520df445042198432086c2aa45719bc60cbc051405d80ba08142b84dab86ce36aa708c4a907d5104604484110bf9383e07180e518f938360e783230315382e0e480d49c07018c70143199c0a0c62704c5490af6194a324c649073d381e0aa816317b1381618885629c07019c2444e01885615a26ffc051026d061e0de8107030d37f615683429bf709e40b68df99afe025a093c041024d37de04782b301a937d62a98df3897212122bac05b0ae937c6103827b04c50e6e211839a85ab0c8c31042cf85aa03041674def9a8617d26f6c61b0c4d04ee22284f68217042c0c541358276006409a4deb88a611c26f4c0f30895379e187856287370dbc1d44393872600741cd4de58af615326f1c0f30149378622984729bbf111427a4ddd88a611da6edc45108e9376622884729baf05241804dcf9b9e119a6eac3e3094d374e30f84d69ba305242424dcf8c2e19542ac4a1d8c9a15623aac37909e91d1e22984a68e270624254c45909511bde16282828d2f1a5c3aa87471b7a1a5c3aa84b50dee15b42b485290e251cae09281a08e2702140438a1d063a1c4a37bc569084e1b6e2a186c5857615b2134c2690a5d1a5e6e7872b0e26020c0438697064e16bc36d86f704ca0a1410e86c49b9f1c4c3a38dcd866a372e261856c9b9302140418dc88d2f021404183290d2e37260ef819e8827022420985fc9b8f022c07780d4809f013c051441f80a208da0e5c1cb01fa107a66ac4e90a590e8601c83b107421926324806e99a7335466c83bd19a533561d883b719a913062608dc588b2129a6e1c1cd0222062a6e0c4a51a3d366e04b8d9b03cd36fe0b5814e827f)) (q (ReplayFast.packedGroup 6 0x296a34fcc4b076a3122227c72f0d3e113c22587570756033405e80610e7a124c39b873f15c60eb4383473f889e112c3ab873d09260de439f855e8e6f113c22587570e7a124c34f83ab0c3e0ec41da83ab019a02f42268d048d3f113c34f87370e5e10bc225875700ce0184010873d0926293426d4737889e1a7c06680bd07561134033806500c2008465a873715cd29365748737883e1cdc39a44db80ce019465b84db19691cd664583bf19111c8668783bf1a211a7e39080670e6a2e84397869f14930eac30f473f8c9a1854236473580c2019c3908a73174a0eac37a8ba3077a2e6c030806714e6018c5ab8ba302ba137c0bd8b71004600546ec84b3072a1acc1ff8b6303661cd457e473984ae1aea39bc2550d751c861d5872107620edc6ec861f173d1cd60cb86648e43018439083af14e20eac392cdd90c3d1c860308a768c1318246b4859d1ad600246b8444f899a113a383c44d15e1113e22783ab019a02f422687068e37153c2434709959a2af2383c437089601843848af08d8f14dc2a3444f886e1c1c1db844f0d8d1c0e1518d888d8f1c1c1db8703086e0eac22580cd017a0194010844d1976107c64782550d8d1c1e21b83ab08961c1c384c499091a1cbc3a24707819a02f4033844d1a191c0e21b83ab019a02f4381844d17551c162ee82e88e070eac22585228deb0eac72046f19c922aca373c6e717fa066459046e78336065458846df80ce018c5dc815516e11afe1f1852c85230a4416646b38192007c0c6832903211ac632686af8bba0b8a355c6ab14c629240cb8a608d571aac527819915151aae0cd819514991a7e033869f0d4b0ed41dd8b9a8d3f019c030867394e60eb4538466b80c601845b6461f804600541cc444b8ac21a9430f866b089619d2335c6731a9a187c335851b089619bc725444b889619cc36f866b00ca00540108563046e1a7c6208c6906be0964653469f84aa095c729835f18fd112e352861f0cd6112c217806700c21aec33386af07aa0de435f869f086a1ac427a838d0c5e1acc30b812308d919ce30f86df0cd61aac06580bd002a0084373867305a608dc72582c9176d1b9e06480bd040200540108c4104aa08dc72946ab819202f41008063003e00543338c9d1776055435546df8c3e19ac06580c9017a0194030801500422ae42b186df04022a7c1698acb046e2ab41298c9d0ccd1b7e030801f002a1b7c333869f0e5e04dc359812314ed1b7e6a6806500c22ae40318a87002a008411b8aad04a62b2c1aa8adb05da1b7c11287088d4b187c030866b0896019c1d585630de21a9457483ad15c6008c00a8e628d4b3534033806500c60ed43738be9196e0d5c3658cf900d60bb435246f1819202f410086e70d96032405e820100c22a7c0318a87003e00540a98e4d14ed1b9e365806700c60ed45f4815918a91b2e21b867c8d5739345ba461f8cd6019c031848708b2158c18786b9019602f40328061002a008411b86ab15722ab4129861e8d57032c05e8065002a008411b86ab18d2096472246ab819602f412a825705a631fa335c06700c619ac55584888cd719ac6f38d4d0ac21c145df466b8896032405e8065002a008435586e304021c1c33586e7044a08dc3658c311c9e135433e466b8cd61bbc248872f0dd11b9e217806700c20f543a784350e720e3439f84910cfe1b8e18685628d97089405e80cb05a6289406480bd00c6018412b8aa714f60c341008a9302b6397a355c44b085e019c030801500421b2c37183d90a3608dc35586f50e06089405e80cb05a62892371c6cb0896032c05e806700c2005401082370dc60ecc1df8aa904a60b4c56346e38e361b9c39a873709aa089417185dd0be61b6616483508d97112c39086cb019602f400a8021046e0b4c32346cb8aae032c05e8065002a008411b82d30db21bbc37184d5059230ec63082030de20cbc36546d9817a032c1698015004208dc559831102a2397405e80cb05a6102407284db000e180425084d50592019461d8c6104060cbc36c43a186c60e82390c06100ca02f406582d315620054010823715460b2437182250e49191e033806500c22ad463282591945136e033806500c20ecc1df8ab48897158c701844b09b60c3432387210e5e130c39d475980ce018c243472980ca018455b8c6704b23292390caab0ac21d6406580bd05a6318c1648721091a1c6c28d8e610e51318e06680bd00ca3294631844c9cc313f406580bd05a6148463182c90dc639763928ce3844a1a62631c015004208dc2308065003e329463083cd0de232842318b8702720cbc6314aab89861ae23acc015004208dc06580bd05a61d6412a825714491d6605e80cb05a6018400a8021046e1d645528aab19c61c0e381823d05921ca2381c2c90e051d6603082531592338c35582250deb1c2411e87588d571b7c11e86f48c8f158c26d830d0ac2112c06580bd00c2005401086ab0a360b4c11b8e650c8e3974361c25304aa2b2a323c6bb0d3e1b0c35f86470d3313dc32cce1f05c5191e35280cb0192019c03186f10d32191c5f482ed1cc233e2323c4ff0a8e19643234e6580ca28ba72ec061155a323c12b8e5c9cc71cbc1cc4d1980ce018c5f78d0d05da13fc67d85671a311aae06680cb019202f4032806300c20b4c2268af117de32ec66e82570d561a9417682c519f6) (ReplayFast.packedGroup 6 0x89c33083090cc500ee1a884dd0c4617e2011c0610136113c1d580c9017a05440a98a9f00462b8c1d68af1007607d4100403b823a390423c81f080470eac227811d0e49004e22780610026008c0aa815715ad008e04d806300c22a041db8be08027293c03080130136008c5688ad680470eac06680bd089a008c1f6844f00c2004c1d5806d14aa00ec0318a81020607d454c81b71a5a1cea011c44f023a0eac0118015082101b606680bd0ba5004e00980e301b2026c1da83b100da33346648291166501b600980d901360ec41db83ab019a02f4036844916760ffc673406d80ce004c070869f019602f41ae82d28027026c1da8065002601b465685c51c86320a036c44f006a004c036813f1c861bc209fc0cb017a36b419582d08027293c09f82310afa088c2bf844f006a026c1db811d07560194031806100ae05e4330818d189a2f8465782d50c8a06dc0818cef081e0d94009418d889e018c2be822301360ed46258bdf036e040c6b84013831a004a0d9c1c31ae1063611f85fc827f026c1d883b719cd028e327855e813712cc033809b01460eac55581f51c81026e05184b3089e04741d5806700c6008c00a81e503ce04fc7038cd9077e335c208806705222cd406c806519460fb404d857f0b8a390c63d409b81b2019c0318bd500ca328c01a801f0b12026404d8e43032606640c68c7b183e09ec0d98cc11b5e38341768cd0827f0eac0f380a3089e12cc033831f02aa04fc0da829109b6095c14d816d0afa358c7218735040a090c27e8520836b019c05e8015036a15c439042d5804600541fc8d251bc20e5209fc31f02aa038c0f280350756019c16a84db02da15f42bf82230b12390c09f8b41077e2d0a09fc023002a04fc1f6839685ab0474011801505aa10466ec839485ab0b54721818c85ab0fe41f6815501c600d4036857d0afe088c2c48e430c720a6c09f8d31082104fe03380210132026c0cc8aed04ea09e409f8c0505aa31c2208c06700ae2d1459f81c308210c7e071803500ce0eac0328063002a00845e58be904ae0efc0b18be700da15fc2c48291160629c41f6809b04ea09f411a8bc2852302f400a83ff0ae104fe033806317863214081813e83cf028c25980670462079a146c2c506a108c637a81f589be380a0f8c1f503e21a320f4cd030776343a0f3c1e7077e0ef467f41e79a020eec68641e586be1a4a0ddc1c10e0506d639083ff1551028e03380a3189206d456a8c42836b113c25980a300ce04740328c3d04ae1b7c030806302f6199a0d9c067003e0a6c151829f19a2383466040a38146139c05184b3089e057c01a811d063e06d40f38093033606ec0d98291086e01940338cb50d06079412b85d1051a335a0f3c0a3063e06d4227811d00ce079c0d986e7168210dc34a41e7836a12cc227823103ca10dc35d818d06b2079a0f2c15f01c200d406580c900ce01940318cb517ce309c64481b7032a09540f286830cbe0d1419482eb05da0d0c67b41b58966019c03281e9036a2d0459584370b221ce459a459180ca019c59580cb017a0d6435d82cd04aa0a34593431f814612cc227815f023a019c031806119d205e436541b5889e066c0f481bb0966057c01a80c900ce007c14884370b22062c193831f0d1206d4662459180ca019c65a80cb017a0084194832f065a09b46628591059a335a2c8c19b02be038401a8dfa852306dc07080cb017a366c34a8b2104ea0cb416685d1031906ee227806700c62f745f38b03086e06ea0f4c0c9017a007c00a81a9149a02820ddc0cb00ce018c010819b0d2a0ca4197826d0da62f440dac27904f607a2051c3ab019a02f40338063014606dc0da81bb176a2fac35984b50899028e1d580cd017a028c22641e980ce17445248c7a83cf032c05e8290831b296c033864704aa31ea051c4b3089e079c2da818d0b02057c033806500c6028c5e581030b2d028e051815f00c204741d580cd017a018c0b6817b0cca112406580bd00ce0cbc1ff82d119a50636259844f02be038401a85b50b0216cc2c483ab019a02f40c681e90b2202622e8c0150ba1292606580bd06b20b320f4c0670196019459c8b2b02da2d5c59a418d82be032c06480bd00ce019400f819303361b9c595818b02da0c94193818c83cf1334259844f02be038406580c9017a019c00f81e703d2064c0cd834501461b9c0c58327063a2cf41a3818d859a2cd2051c1950326032405e801f002a028c1ff83fb149236f40c64a4980ce30941de8c288967019c030844f09662ba239dc19b0e751cf6043820900251cee06d8098896712cc230806700c2118c5248adc896704742598dd90e7512ce03380631bc2122425884b308960a4e39e84990e8908c600a8021052608c25abc3591b592c860ac8d7300d92bb613e809a95ab0d643494241840a0902569c3550d252b461db83af15a1113e2278acd8962380a55ec35b09c52ace1da8ba6949f019c5278aab95560edc1da8cf0955733ac1df8ce8954f01845518aa707662bca554cd03077a3442551c3b715452a9e0308af695470ed468b42e984560ba4545ce1f09f529c606680bd089118e652d80e300ce01946328b2b006e09f431c8d7f00d9296e15e82570c8d1a063408d14949f019c0308ad315ae0ecc56a4a4d864e062a227c44f0e7f12e470147378a7215aa383caed07e6))) (q (q (ReplayFast.packedGroup 6 0xc04199c2b7049904160828d9f0b520cca214c4290751031e1b380c69683087412d4b3d8932266216cc2d9167924164828921091a244a59fc0d107512cf616d803093ab0ae412647c58f8a1f0c24e89d48f8b125c24787c49677117416d855480bf0b841b5400180be000259cc053026d04360868d38966b155408984868a9717dc2a54b2b891a3412593c4871b4a120a592c33d1b512c861108280962f07bc7094443866a36a221ec443087a0352275c22b1add05b6275816c96070e2c23b4aef823a0de423c45d184561742576c6310b96346a56dc68305c511a6091846895ab18c422285fb0c7e1c0c1a4469f844a1a7a569c22b0d312a162468a8495a30b2421b8606957f08843b84abd8a9a2aae09d863e9553078401d46078c0e1532553c2c51a3a2a8e2fb83489533389c2a64a85886e374a2c8ce2f0b212a0e6f782e494e308f42814a5d885a15b252dc01b005604da52ac0f500fd293e02681368bef15ec2fb4a4d892a2542381c3310e0615aa525c535096215a2524c2c5058622524f2c2c50586225a44fc2c30a91226622d85548fbb0b244324565861a15923e3c2c50a9118f630d863c8f7f1efc47c82c910cd1efe16282c31131135e21784b109ad199e24b86668ecb0524183471389861c4a2bcc2c50af11d7e2478493092e1f1233ac2c10691004e00986748eaf3794329400585460bb40aa80e300090fa61f4873d884a109c2b4473b886a151a16fc2dd05be00c22b7c3310add1ce609282e48e6b04942cbc59705c91c9610e82e28e4317cc1a847038a6a15220bcc03105ba05e237ac2c50456365a378c1df09b11b7e08e8dd88da704746f045ad9c5216b2365c22b044a219a276c4ed0aa91ace115822510d91ac607880a08d3f08ac432469783be136a0d0c11d03411a5611088748d13014c1cb4683843a230a340c379023a11da2bcc5790ab519f6115822510b919de246837f08c9187630e85f48ccf048c6e74665843a22d2234c49508d1198e09187648cb3077c0ed87a089f3196427c4661891e04946e7465f9c6618c2327c48f1b9d0f9e20d83e68b2f165c2f1464786de108c1f3464583be076c3ee443b887620c231cc63913c2127c3ee4639893212743e34637805a007409b462f82460b9230fc46b0c27185c31745d78a6a2f922e9c0fd08991746358855e8b8b109c2decd2707d516d609285b383be068a2cbc61708d5164631f85468ae304942b8458b88ba155208dc14b08ba046a2b8c1df0a4f0b946f7835089b70d44259c64f0ab512960658030889f123424789e4887707743df441183c21d7a1f6cb75174e134c5d6400781ca001a1cac4591ba10cce1508332847f03ec11f41e5885e07921c1c03d15d90a2e1508262842b0854145436580b619121aec4ff0d2d04660e8811880f7011403d431f83a23702137c52704dd0ac61588d20863308ac27b42d5866a15b2142c087010608ac14282d38bae350c17142d1844a13da149c3370ad50a4611084f6846f0aac12840bb8056006411b400181760004005864885170bd4127423f86be07fa118c3711b6502e605c83a283eb0d5c18c41f188b2130c24141e9898612a20f3c051027103ae0758b25180507961da81e8838703dc16941b5836a2bcc31b8af6836b2a8c39041b387020dfc44f4119823212920c6c1d1021505e62aa836b02db13b4018413f8a1637ca073c4ef07c214b206fc0df01ce1fec112880481cf0874110881881bf1fa43fa822b0fd5033608482f71b7d026e10b82ab049901b61dc83f5007e037c20483631c7e18146b485bb0c260e0c248843a80bb38e42ad401380c60eac227809b002601741db83b517de390403180650026026c227805d076e2f3c03083b517de04fc5ec8257023a2b345f884df02f62eec0af866680bb018c030811d07562a1c1d983af150a2a0c036813f149629fc0668e0300c60184543811d09be05ec53c8e4302c2066c53d866504fa0cbc33440238b1616f41174013889e040c04d811d00ca008c1db83b502aa039c02e8cbb002638ec3498cdd01c605b412b829b0afa088c6b18e43191e36bc10282430366346468a401381ce026c01183b5076e0174227801309ce05e40f28cdc82f3019465d81551c8d0176073844f004605540818acd09720172075c19b032a2c5a02ec3ab01360edc1d88013089e047468482d500da2af404d83b5089e00d41db80cb00ca32f45a38d130d02020c1b2816d0afa01747218c9681cf2b3404d83ab08961bd42918aa681b32b342254023889e0474011873f019b019c03184891bb212c42258293091a124c3ab4023889e040c04d811d0756018c0308023019a2a7c0bd81b701b210242078af11ae22bbc397859905aa19e42c48ae306f6010433b873b07f6297206cc02300c2113c08e8063019a05ec3308a9f00ca2ae4009809b01b20bb456d80e700c2113c08e806302f62bc421b84e70cf9039e0db806500c22ae40818db515960a6c073857481b319840db806100ca2ae408183ab019602f402b86450b32036411380e901b6039c5788a5d159601b4571836300821cf455f828b05a10366032806115720a6c1518acb15a62b6a066c2311b6e0324030844f0026040c011809b04622bc420483ad15c6033405e81ff04020eac6a4861e819b01940308ab900ae0d7c1ab8acb15b60a6c07582ed0382) (ReplayFast.packedGroup 6 0x96a3c3c78711c61334487878b091e244e48d8dcd11e5243e3c3848f11c60b24436439589860e52471c49111c62174164890590d2215c34c89050c621794172885b024a1a7c38987e8920b3894430886b0d3e23fe26184591ba921766f388fb11fe2172312c62514e123fe6f38ce3119d238e3c6876f19c61df23c3c8a511fe218c60188f5120a146c6a6890d121e238c11e8de70f0e235411282d10c4e18c42f385e505e2055c1734905921a244c4318d8d11a9229626683ab091a126c24c89050f0e379c47a8c03091a10dc46a8863121a0894171854d0af61782001c4090005228622983e3031a11da29fc50d057112f625e853f0ad10fc657083f115bd1f465808be2836706cc3e888ae9037014c31b83988fa322840d9837b114906ce0d988a081df206c0778121024a1e92077c7d1023e258a053c0ef014d2b5e6c3856c8b2b34a42ca83d48bdf05ac2f784cb029d165620d83e4824f05845e88595024d2a5e0e481ff01820d0a1f9c41d091109ce62b83f31645039e017826d04e60ad40734a9595ae2a5454b825518752a5612c825315292b5e6198a9304ae30c2191c32302310126024807c954725ac43c829111ad2a065518548908300b400e813084f309e4420811f12b909e60908123102909de13c8b37165209dc5984a6d95ae29b45aa8163150129b60ae815714d922663af83bb15d11476274851c881713bc44c42d381fe34ba15dc2d304fd09f61f18532814303cc05041c5881607142fe427b8576382a13cc279198609ec640427984fa09e463943e787f6378c00e83e6848b091401b85be98db10241d68d648f9b0d9c3e645138a261552635c4270a4a3842632c40d054e35aa61cc0e102ca01ba304c609073d2f1e1d68d9c874716842f683a286eb14bc1ba45bf8b7e01c25a6c5150aa903de03080f701a92b8e1e9807e8b4b105c1d14187828e16940c347cd878e04fa3e2c6751bde1c923afc75f15c60ed4682475f875a0ec4578449f8f8a1d7c24f84990f99133e26a84cf187123e60ae816302ca2d323c5c8f511f2123c47e475d8f162f1a14ec29d0eba200409187fa8ebb047c09088d4853b1e1c3ae81250ef90a6614c8c6d053a31ba14cc299054231da631c1b7028931360268138908b014c09c45758aea1824007839e90371dac42281231035045e08b818a989721cc33e889a98930ed41d68ae4988b03dc03f4bf5803600bc1cc4aff886a1372075c0eb15fd2c7619b8da895f32be45ad4b1b96362fd40cc8b6895fb066458e46e78dce2bf2170c02f005a0b82621c4c30ad11eae3c987ab024a1d8261ec1c90601050e0818142848b081412a8244985321ec4b8822111b1015602a8d9907311a0e365868312393096240817a93c3088446a4847844a13e22ffc20504870a6c12143ff8c0617fa027c3ff009d07ae0f584bb09c5113e4fb844f1409124e249884693af278422789d6908f12644f7481f908e048c40f41f383e6139a5a0c4e90a5d17262e48b4087d713a429c852e86eb0dd425183ea831b12b40c684a6983f175c1a44a1d9bbe2872602c01b1b252abe29c856895332a6427d44cb899615b2384cc050e122aba602cc0504ae09546404c0598d609646544c038592218a5fecbfd191a10346444bfd8812105c64a40e581ca0384622420b8416107a5a3c4510292121a022c045168d2fee47788cd044a216a5ccc4511bb211c40298da696e337645b7c05308e12d9e0cd81951615297652e854296c72e642b64b1f89c203f42714b0f961e06640ca8b1e961f2c3c0cd8bfa95fb2d8c57e4afb96ba2bea57fcaff16ce065c5ba4b6196c2065c5b74b6396e2065c5b14b5d96ba065c5b5487f918e21fc115886c81bb0874110897c807b00f4496821d11cd00f611282211195008e01e827d004603725eccbfd02ca05645ec4bfd980629fa5d5cbfd02ca2eaa601c15b15952ff6556815b14f52fc610b824c97d70434098420f841e107a5f4c21904d92f9e0e783231b752f9610c862097c3155c2914bdf817e03442244791812a1e425eec01917b92c36043808516192f76016839680bf00bc016805e813300f404c4bd181d236525e7cbb704a20454067814e808f011c09b4bcb87c612b215cc2b904a1242e2a984848f17242c3c5848f0f0d2f1e489892109221e42485c49d092e242a5e1c5471c4e13d25dfc45d090d2eee1fd8de89773130c6e24bb7842e093a34ec08f01160a5434e427184e209b410d852c976b0c241824591886e16425d6c6150c192eae0ac8bc68e9f13a413446ef8762341a335c3170cd51aee033806308b2130c24545178d761bbc671874e87070c1c2a98486844f145c4ea40dd81ba0e0a02dc05b044d182602d8608974b095472a464988c60e1a003c3bb007201ba001c159000e0ed42ce8141001e000c3244b9b89721392362c6c50ad115062a0856a8eaf1d5c2ad43df87be129a5ccc33b0672035256bcb9915ae05545f0404b809601f25b6c08b012210125acc14b090e10a42424b5782960c0a5a3c0ed0149129606284a4968b326457b8255197d0da6048836885530aa4157852e839b0aa41364111839a04440a74191839e06421b4c36900612cf659e899d092626b259ec48f16792a1e5438b7514ee05645ac4a8782a62a1c0af8bba82a7054c0aa8a9e96870dd41f245df8bbe0b8a2d4c1491aa2)) (q (ReplayFast.packedGroup 6 0xb1444e4681882e0e8a293c17519e5034e6d680d3022d144608781e684c7082414f826289af05640af8b4a81ff03fc6d1832b1aad113605f80d1089912c620084d71ba90a5622c8484829334ec69e411781fe1132028c051022e12c408b832f064e20ac193832f052a017c08b89ab0292144408b83270f96222c16485708293045c0a483271365144608b832b064e263a02fc56100be1a021a5c34b0a2229344af434b8f321e84246879c80bf1b8c2288db10dfa0d2c02f85268d0311446ec8db10dfa0d2c4208527878e10a21a5c4510695144624d8491129912ee0b781fc852b014408b829509630c9c4db434b8ac62e642424295822e0c9c195898f02920c9c08b85111aa626cc0ef888b15a2266a10cc36709920ea2097c4350a990146193814900a2045c4d94051822e0c9c3e584bb00a2388424789aa82530b2434b4051822e0c9c195898f022e0c9c197882b0f9612ec7108117064e1c3c0ef87cb0976014415e852680a30c9c24e81290e5e077c3e584bb00a22a0c1a5412988a211c41bc805d0f6d0146198845108e2376419787cb097604bc2d681a3012604a4193805f00a21a0410c8294842f12c4378412f825e11445a3881d06ce154410b86808f970c9c08b89368f1f25a4247895c89e30b6401884f11c6d12ee08e8dd9022e0c9c49b8327065e045c25d8125105512ee193832f065612ec3c78327065e20a40a489ad03be2224051c0a30db11e3e193832f022e052408e8dd91356123c41681251271144608b8327065e20aa25dc11d104624bc0928dd9131905260a483270656072625c856d1c26072456b4421877a0ebc539441d91f205840a6c15b14bd052608b83270e1e12e419781490656138458f84e31c061f2c20e84888293052425d814d09c6242c61e414982920cbc19584b90f1d052619781490a221e9c6fa84208f4f005400f80610f4d10866eb84210cb514460a48451037e37646d8872f025220740b68510903b2cec71b813105b20d9c5a347cb89c605bc0e3878e883b107442e47a7827205f213cc2790f9604943cf46f98f4e1be43ca47a7823e048449a4071875601c23c7cb1f03f2138a3c2c0f915c51dfe2838daa8ecb072426547638ada10866db84211c251d7e09285ad0f0916162c2881f0242047c4b345858faa1db409287a8842f085c3b245118aa2075208bc32f064e045c3af448b981e2fe46048bb30b0a2a3a213c9711032077c4a3411788b2130c62181e90ada045c19f84a7084e370c292851109151d7e193832b09861d7c0f446f98df220a409187628df3049408f87b28a87116426186f88a2314442a1475f8ada073c56b46fd8ac62e6424346fb8e5e1a0237cc4a91b86121208bc459098607a42b68555039e045a264c4c91c011a06094812f0061108607e84208bdf04242f7437786ee31aa323c15b18c517ae0db85ea8c6703fc3bf44d988122f1a072c0e301c9106e20d8bba88eb020c58641bf88a22dc2027c0f3009d04160df810482a7055c0a9405180a2352a215c131026a014c6f5434d869a1d7c1db83b3075e2b821a6c34d08560ef41dc8ae6885733fc1df8adc869b1e3c68042b7856e0942152c55f0c9a1114710868109e907161c0848f1439001e21589810df625d423a8965091e24f43238a23114a252c37d89750856260423a8965091e156444c897f1b9e24f432a86230c8e193430a846509ba0ca440e81210f4e10dc4a9843909b21be437e842f06f2156432b85fb0ca618cc46883d514160e7400385050a0215f41528545038a0d3244cc42b13021bec4ba847512ca123c6e7893d0ab2195431186470c9a185423284dd0652207409087a709fa22645118a0b11a305dc5204647914a252c37d897503be0ca440e403b83be00ea23ac47512da130c0f886470e8d11d6228842b13021bec4ba8d5508e2254c24c8474819b03342b148cb888e2912215c96d0ac2130c0f88c430d8a10ac2858542914b25b46e6893c850f0994143489992fe0eec4a9842f00d20de41d283d488eb0de450e897a871f04bc1c7847490bf0c7c24346fb89721bea37fce090ab51bee2b686ff0df62c7c27184e10ad21086210827a90bb36a413d865a8f1f22646864787896a15a23c2c12503391dfe210844c8e6f05dc03f44c7898e15a2357c4c50a7615a232fc53919a903ee07d82008be3121c0848b26872f07c462187cd1bd50db619a87368603089432f82d083ab0c0418182b717e103362288dd908e2014c1cb836d06ce120c24381d5019a38da1a7c53518850b56452878705aa0d3c24886af0f1a241435787851bce0b3c3bf8563061a248c473823d0f1e0d242f882ee8f1f0cc42b5853f14511e1628d89028eff124442e87828d5f12442b186af059e1dfc28d885f11c623423bfc4910ac61abc48282cf0922238c46e877d061a232c11e8a2911ae11645db46af9a9a0c3c3bf87850efa1dbc28d86af047a1e3a1a7c787121a218c56f85350ad60cc4489854d09aa235416886310bf60d3c475833511e92b7e2a489138c7e111416888d485ab244c24789091226123c56f88f509860b544754adf9226123c3c3855b0ca6195c2bd85fb0a921534484853509aa130c2b7834e92c7077c3034913899a244c3ae8787059e28cc48d83950625243e2e385f304b60d2411d8e5891c708943c5c23314491abe11286af0b8e) (q (ReplayFast.packedGroup 6 0x35600980d48407004c21f4031802600c20fcc01308ad07d6164812e839304940908798834b004c0d241bd870220da0d2c4b90ec6196a05ec2a91b05018e031800713c602f403189c1114e062e168817f85922b52099c3e304fa2f9c255406380c6116426181f1094e0dbc2118aaf0751036625a854f094e14943c340cb8aaa032600985d8813f004c25a8e1901910266261829480cb14e43a7406380c6158405e89bf019602f44df80650ad60cc41a4809f067a261c2fa85e905de08ec4ee809909d2148204cc0650ad2027c4ee856b0a5e0c842aa847b0a321482031c0650266276405e89bf13ba1ccc398809f13be03642ad864d0ca6195c2ea857b0bf6018c28e826912020b1468e828d069210d421884390372077c153858f0a5e1624130828101320a0a031c55b0cae17ec05e89bf0e661cc40bf89db11460b241a48351147a018c175823d046e28c20bfc065017a26fc4ee809f0e9e24041628139859e28f2032c5350266276405e89bf013e0ca4032883b03be04e20bec7c704562aaa09cc28d0bee1f1a099c65b13ba14e44ed8535013e2c9405e89bf130e228c164854914e1036605e89bf0dfe032e16488a2817b0c9404fc99b013e267425a80bd03b2138a04fc9a3133623fc04f8dcb1335027e4cd84c3013e262c19b8983132e268c2b48aaf0a6a268439d86410c4a221205ec09f1316268c4cd80bd0ada0cec065899d025a111c30480d906ae28fa096c3e31baa12ac196845f031503662238609144102f6261899a813f24c404f899901b2177417182e5024a209405e821d1109036631a89a3133607c42618c43073a2abc29a85011341027e04f89a513360e5c2b0409f9336027c4cc812d08a61ebc065899d093a38842ac811d0c9a11dc30783790986036204fc9a313361184099899d167a19842ac88250c9a18542328379133e0e042e8899711d2027c71541339336199c3d78345072a0722096c99b1332114c6a3854281b3266c22989a30e8e37541ee89970c120fda065c013133612d438680c98ec61e1a05ec329065e23a2032c901064e266a031c1b90dfe1d5c153840d01d2164a030c38b08e1007e1f88a5680271cfc06c8012802b04746a7401380261aec35c40138e5e05f4009801f002a018403181330d1a04b472183590195018e5da801280c305f439f80c900ca018c030801f002a05fc05e81a50272390c0bd823f0e12147c3e88714834b018c0be87a6817b032405e81fb0ce2007c00a81330cd505fe192801282fb0cb400940cb80ca0184065817d14ce094c535417d84aa09645c3412d860a004a065c06500c22ddc532825716f5015e5c38a6b04aa2dea010c61309e9004e7218021040601840098aad02fe1a4c56540138026080c12b86930469004e01080130406032c0328c4118d235e40bf8ca68043004c10180cb0042390c6bc8057046a095c12c874080af032c01082031c8635e4032806300c2015c53f806794fa094c53d4057819605f401082030192390c1668d79017a07e40d581a50326145c009871d00ce01940308057025a2ac455a8a8d14a21d0416382bf010a06f46c885870bfa102420a84df0e5104b6065817d0042080c0648e43059a35e405e81f9034a064c096806105ae094c548818705d60bb40fa8ac285af032c01082031c8635e438e806105922a92166c0130406032c03180610ea60b5c6bc82cd04a6395a16bc16302ba09545a742cd80c6018472840218026018c0308021059a107c20e82d6859b1a4c009820300ca018c0308a9517b205940ad8bab04a629f211ac0130406019411a815d18fe0954653423580ca018c5e082551791004e2a9833100a2112c0be867f0026080c38e80cb017a019c032806300c200540108669059a08d416082210e12318428d83830cdd154e225817d0cfe04b400982030e3a032c05e806500c6018400a802100a219a41668235058208843848c6118ee146c33784f705e611144874517825a05f406c831a882b019c03280611576105455a444b82fa0c6c09642d780c6018447c8a7902ae298a0bfc06500c209641298ab882fb04b40be830d02fe0b5c38b417f8e3a080c164855b0cae17ec0be806500c605fc1a4420382fa0b5c35341ef888a0b420bfc331060e154c3ac417d88960c4c096413795aa13da096c13702fa04b43978678825b07bc096820302fa1a0408e8d4f0dd104b606480bd00c60184340817f025a07fa0f7c72f03dd080e0be85630e8a0184031817f0d0204b417f820282fb04dc03180610a2e04740be86bb0cf507be031806103dd145e2b185170d761d2228bce030c9e12e428b41ef83de05fa09bc15100c6018400f80150e5e04dc53641ef83de1e9a38ec6bb0e39112e566873f08951f4603380650f9713a429c85188d7f1afc2a78dd48ddf096455c41e583ca2bcc3778d0e8d030184031817c8c7b14b429982b517d107960f28c4915d5182621b8435132d152631e85488aeb086424343ff8d0630a20cdc19b15f10eb61d68199032e2dca1d6ca0d032a2c8a0cdcb1b0336065458443859a1634441d68d16807f0fd401f83ad06c631b41ff8384828b1a040a2400b8aea002c304470f836e070462746fd8106022458944a3894610945a143a3874635c21c3cd3b0c8d01062318041070d192602083630c911bc658087d1160a0fd45f6469790da) (ReplayFast.packedGroup 6 0x250440985930b1e2c944af4593858a0c9c46a45878b0e363402e83810b2622222c3c05d06f20e042c389348b2701745778d4e8b1f077c21a8606838b07142c9855b0c9a177420a8933064e10262c788d2838b164c02e838106f2363420e80150aae0c4c2ad8a430a3e0714204840780ca101a2c9c59310ea13ac2f4c861064e221a2c9c59309d601746a783790702047423c85d99112166e19388628b2701741bc838110ee16466f58878838b10742ad86570bf6166c0e285930bb2077c19385911bd60a3446b4591851a16422ecc8151bd6204a2c9c59312bd1026329857b0b3610246f585d18716235a204c8d512ba15e420487c68b37250c6f589408b2737ac4b441c5838a161e6f589368adf13ac3ff41c5838a24d222ac1251a9d0dd62a7837480c31154030454983261be213cc19304f1026e04d8306883b0cb4195841c838b24cc0e28959070238e220ec5490b0e164c6c684eb10ce21846a781c50ab615bc08e841d10c5164e192862910e20884466459191b2234c0e288d48b0f152422185910b0e13ac42d4591888621c42218549119a163e11086288b0f36342a4456f89d621922afc22111ad15262af856f0a92230c3fa86611a9e22d408e8de1117515262b7855b1c36193448b8d4f0bba04746f085488adf236c43e895b12e20b0c29e455f8886223c221865b0a6a115c47745538abe19543118afe8a93243446d8739100915061708d2683ab052c0ea44658c2a1192190c4511bb22dc442083208a7b156c329812f8af604ba143c2870bc114ee10e8a248a67117459a43d7971229bc12a8b7c83cb07941eb806289df13bc34b4277811e09da296c5070e3509de04582770e121a721cdc39b1be614c2277c2c909dd09ae13580d48a3b14f429d80d48a2f13dc6f68a708a030ce42a044ef858623f2051c48f0145137e1648962896b32fc64c8b4504a635846724493940a21540ef89d288af0b0c37f44078a722d04557856b04ce101a00bc017034909ce1398c50889f2c3c5b08a0c880f12fc1a141d19b4a074211ccd23047215aa202c52f0a6213bc1f241d183a615b20c7c18f039f073c0e8856c853f0a8414f8cb281cf0dec1bf883e81930324073803082670de4217840081b312d406c81330ad9078626f840503c2213a202c7c109be20d214ac4570ed906f641c81bd107903e62038405089a03e414a43e189de039e07383e0875f275c249844e870b0e141d78d070766340a1d7c3b9075e343a278c53304da14b226fc1dd03b6273a22bc7e103be1f021f0c3e10a650cfe22b833e81a30344242445788ae0e6215ac2b50d55137611e876a87631a945ce83b1174112ae3398a74889329941298a66867f0cfc22483bd07722bca224cae5077e341a21fcd3107e611221ddc3bb087d03460688d5a88ef00b41cc433f9a16345c1dd8af6856b066c12a833e84db0ad4136446f98ba2bdc0ac8bf288db11b43618aad04ae31fa236cca70dde31a222fc0530731115e1b381b483f7030406781fa889703e403f430386660c0a21fc3b1184d0f0e21983c2887b171c12f44258b22292c54244238ac211446ec8db1078e17c21e1c37b02420f0c5d6846c883b109471c42a586f236c200ac0071ade107410e8d4f054a00543fc8125116d1076003841d1a9e04741528807024a10f2152c2a5087e1074003855b0c9a1774211443f883a001c2ad8d4f023a19342ee8329087e1c942258457083a001c2ad864d0bba353c08e843f0e4a1fe222bc739116d112e2ad864d0bba001c20e8d4f023a0ca421f8725117e001c3698d4e887f247c40389190cc23784488443d9bb2244220ec007065e156c6a7864d0bba005421e8125083910f6429855b0c9a177421c800688771b7c6a74439882a1fe2218c48f09b90a9658b82a4885b155c1898a40884b0de46ee42a5854a109400a87d3091e1f7c04f87d8884b0a9424e8497002a1d0c0d289f0802b11442398015000d0fde3ce848f0f410a96152877b0ab219342ee8007082a1f8a152c2a50ab219342ee80071c3a0b8c3fc822507ed0a9615285590c9a177400383290847224439288f0854b001c2ac864d0bba0a9420a832713750a962ac864d0bba18bc20e88c5117e114c152441d93ea22dc20ac22505c510464f3843513dd103611e8948857f19f46258221119d07260e482bf101d0e5e32c8396881314d425a856e87ef214c3f18e1d000d0fbe1f78645087627321bac42506e9000e0708002867b11bc19e43f5810a1bf21f8c4551605091612a824487df20c43b481e110990e5e20888168717195c2fd86530af60b1460f87c68707218c162889486df12e46d4835709c90da64b8848f12c10cfe57d8b6715fa2fda0c6c18d1bc10cf60878b3886432d64098410583320412138c2710a610636229818c860b1a7c43c42cd867e03520fcc1f908e611c41c586fa83f311540fc86fb072211e20f5c4bd059a07aa0f9ce31085a0a4a0f5c1eb040607ca176caed05210b7e08e8dda85b329742b541f383e6035216bc0c11a55007e00f870707de0fd452c42cd867e1502009c0130ad10b1e1f1865e857f0724331401380261d8a154c01309e105b6009816c852b004c2cd427b802609ea141c01316c50a06009836884fb004c21e426980260b6211fc01305bd05e600981788477004c6fb42358026371a0e5c0130395))))) (q (q (q (ReplayFast.packedGroup 6 0x2f02026c4cf009a087c434822910f901361d5804503b213f4026817b05fa0bec05280e1187209142bf8583170e327c2dd85b7037202e465283cd079232843248ca2817305440ec84d517a20ffc0ca8e1503d502960ec8a6b15622b0c10282a3048e17042dd80a51592135427383fe814b0eac1e683c9158a1924563404d8172035c07480db01c2078c5648a5307fe013422080a481730eac022816b09fa05140b8818114fe2b3c563850d0c8e2ac42cf85a1040a15dc2f680b9048d060627e8c39048a15f411181810a1a191c5ed41818c8e2f220b8c4fd0a16143c5678245195505161d5804502d6054427e817114fe06dc0a283a5158d05c60b58151075613f461c82450afa088c0b883630302143c2f58bc886c7105c32383a117a5060661c857d044606020b8c223075605ac1e38171030317ac5ea41718c0613f42d2404589fa08cc63a8ac1006e038461c82450afa28ac301850d0a1e333c2d28cca8087076411982eb0626156c63a81811582194c32b84cf023a016401b80e1187215ec2fd8d4f0b020d2443e88db0de606e422b8c651a3900fe09c85230756147c27e84dd04660b3c1e883d3079600fc18982eb02e100fe63a8cc9199a332c021803f18da0d8c59986051b1e01120b8c1390a460f4427784dd04660b3c0ba817106ca2f045a98bd308c611e42624365859e04e429183cb09ba05d41e983d10a3e13f4277838706ca16842f68a35147231b451b438797222e4c5ca838718d904e626e81388aa315f411185ea89df13741678a3a89b30b3c512439f859e08cc27780dd14490b7e02e83791b1a353c16f8862801f0edc037857d0c06088c1cf800f1ae105260a484d88a5f15a46d0856a84c31754130852e8a97187414842ed85860884176440991fe1304261840884031d9410045478a960d220e4c1c90f8620e408f894c89cb1fbc43b811f0eed00a60ec8028850f0b0c392821d050d03d607a8736838f13942b0856d0ac6071c2a3854f85f612222a3c4e50ac2071c2b1845b8906122422e8d5e86e732ec66e825715e1071e09f8563005a116c242816f038e0dcc0a7428d851a236a1dac945058a23621d9c547076a2a741d98a9e876b0ed41db8c588a8f314c54d83bf18a9037643f854701ba1acc46f4547918e03744924531858608f42e4872489bb10c426e44f195662e8a26ec89b058623ea04dc5510135090614d82530481133e15f8c4b128e087447d405f864a017a263c3d100951316486866512c112c6258869511a512c62758d8d10c1100e0458091080512be0ad815d154112ae23d86508687030405f834282c30b0c164878282a7058c5d2815d16a1053654388f9029a054c0b08a78829b23e40a68a62855b37f41568d7a891f0b243fe447789ba1d8207dc07f0f0a03d427340cf81f6033c6bc4465803211da22ac2ad0ad50ae615b82b90ad510c616482c510d110b662d8c5f0a8a311a208c76f058a1dd2204c6db0ad10eb61d68c01075a2c545b24333866627542b541d584d20754018411b85b6046a200c22513c10fde003822507ed0c16182869f0abd0fde003822b10d503ce079876f044a1df21f8c2db16ad0ec61d884aa87c721041f8431586fe0c521efc61f09e9008603180210ced0c5621b8b2a84d7133c64840f384562afa00ac01505fe005c00ac0a1065e03642ab8015062a03cc2918a4281e7355406c8557002a03cc18a8a40802b028419780a104d6352400a426b81b210b200ac01511fe09ac275878e84d7242424789148267114c26283de81e7155c3ae84eb07ee125c24e895e81b30cb4050c0e7002a028406c81330ab60c9c0798d4f024a0474275805d06f211e448440f38ca615ec20480f28267156c275864d0ca611142bd832710061d5407940d981b2028400a80e711fe353c092811d00ba0de423c89aa81b3005407388ff1055028605080e7002a036409988ff0ab6195c2fd83271286235c2bc828d0662077c6d4896881e70f8c2008e2b16da10bc07985470a6a1afc2638531098a09aa099c0d90142156c329857b01ce00544068815064e1fec68e813300b90366050801501ce202c49b855b0caa188c06c805d06f224e449788a10802077c49a842f086110261bc8e3881430cac2048411014213ac6c686290d96037c330886281431044003832501ce01741bc855b0caa24dc49a862312720f8c2008e2b091e12c4050854f003613c2208c325095e06920e2c13b126e08ac47640e7838a039c4ad883f1a9e04740928dd913cd06f611e897881cf039c0de846500a211540e285530822353c08e8de1122d154e2a981c503be353c08e8de113f1154e0e28d4f023a37844244465837a11540e2841d084e12cc36c887c882312cc14641bd85fe039e073856f083a071422a81bd1a9e04942088757058a0da64d78327121906f64b8842706d2154a073c56f038a2134421848f0aba1934232884901ce06f422c84c3090610d452283c9148d15be0e2856f013e156c32685dd12d61ce44f5456f813e212222ac1c5083a11544a38d4f023a37844e44455883a071441889c508aa251a130c261164107160e28409854a01720e2c1c50b0e0c9c2b7840909d6353c09289068813102443a456f8ade20422c3c8271266353c09289a6838b01741bc8db1038a13ac6c6858700ba0e042cd41c58b0e071420e805d0702) (ReplayFast.packedGroup 6 0x66c11441498ac60c3c6a6806d022208c4192832d026a002c5e780510466015c1aa8d5d07ae053c0158019020207340e98149041209740c286b105690976530825516b5074e0bb8a67171e05945b5406d8462158c192832d061e04d403681d2829329a412a8b7880db08c42b1832d061e04d400586190ac235346bb84c707a60f2c506804500a208cc0cd80df16fe2e145c08b8316b62d3c0368148845308cc06f876b170a2e045bf806d1705066e11986e7033603ac22783ad00da0042077c6e701d6113c03683ac808b0444022403d941a08cc01e8b77170a2e0c0cd8b7f170201b423b403d81be00f411e8b5c808b217c244400b865a158c1878d4d023a002c6ed80ef008a38f417680b980a20a72005c61907560cb42b1830f1a9a0de436f80ef008a38f400580b90a6a15ac19a8549101501163d580451042048c40440c78452031a123c45d08e5091622885751bb508c61ad856282b72da45c2815b169d03464208135075210a422880d08453006400e8b3f029d087e1df806283ef0edc03141ed830204d20f5cb8d171e0ee45c541e38a1615aa0e9c14d02ed07160b08062837301ac031419982ba058c5a741959abe044e089858a80cf019c236418d89fa18620aac32702ed002e11e822505a2189c31885e70c36172c2f282ef05e2140c282825b04ba0b9c0e082a70a6e0b2c0aa800a82af02ec6ff415396fe2e141dc8b82811f023c5ee406780ae054c0c6815700cd015e02b844904b2095c5bb401f8de2057400f418d82a639420c3c2af08a9060622885f082fb30dc549816316d1051e2638e351bb5041e0918596820b2fcc67a816b175d023e015802503f21192045ccf505d60234047808b185e331c5a4810717e60bec67e8147020a2eba0a3ccf5020e2fcc0478cc705fa0bec14f808b1692009c175841f197e326425a85c31be1041e0458b49011e331c0468c2f004a33d41758147020e16642e785a302fa2ebc0c082f919fa367c1508df10326065c64c8d3518b906060468c2f028e167c2bb85990b9e023c6638027197e163425a8d4504ea098a0bec2eb011a30bc0458b490332061a0bdc4371c5e38b20bbc17701d2027c3da41778f721edc0bd87b502ee05f43d9818d1bd60f741bc862b0c2213d20bec43507020d3c5e1417b8f6223fc3da417780a21e043db814502ee14d42b5833102f60cb43d64137845604da0b7c7bb00261edc0b7862882f7152c33a41778522389c44f417180a2027c3c4416f844a05120b0c49b092a00fa090c4e50242048c3f541458ee6004c3bc832715a61dba056c0ad0ac5050e07e843e827312541e1401785fe005a08ac5610ac6114471b8db11732121c3bf84b707e61382056c5611b52196c1b78443015902c629c83eb00ca02c201cc039064e03a201cc039128a0ed446c887b15aa0a444b8403990f604544bb8563007225cc08a897711b20c2c49582ed12e100e60038539022a25dc27481430a36254401c811512ee001c43d88d9058614e42b583310272158a0a1c1150ac225da01cc971076a251400388d910f60b3c1ff823318fe00e412f82610b8d04e61ff823306a60d6463b41158aae25c400180d912ed040e170840a81e7058420840e9809a26e206dc2b91459035e5458414809b013444640b184ce14ba02fc17d0bae1bd2026cce31271010e18d830280271e8c02187a90026036c0584043800e03643cf8557008623fc3cd40438f521e5c06d87a1086a010c3ab40138ee2004c3d2804d0a6a158c185879314e218d4222829106561df2026c56b066a1e52009c0131aa61e62009c66d00be1e943b880d70f360cac3be82c300261e8421b854d0c7e001c1b682c70389004e280804d0026139c25f827c80bf13f406d87a1084a1e74196805e81b719b40d240b181621df43cb82c50f2a0ca40fe8397059e287a06bc7a301ae03643d440d78f2a0cd43b887a31a9a15ac3c985350162004406b837d0f32354c28b87a481af0cd42b5853501721e941b68006817329c46f684f481630c9c3ca40ad8676158c25c8da9015a02c40e98115005a04fc24140b18912242c2858230815b1b8c6f3865c814b1f243c8876c80bb00f4437885904562202008c0f3002101360fb81ed0a0212f406a40458242047c494404385921dc201fc8b312be338c4f74039877a0efc54c4035844a0b2409d843c802b0b141618872800700540018629073d00562678035058a0b2400a83ff059e08cc34e81a4802b133c01a82c50592215c001839f002a0c6c079849d1481005616f805d070212c41828395002900d6167839f099e1d5c259835106920cc46d483ff09aa28ea001c39f04660b3c26e81390a3e148c27e8003007e0544021831305d600e46198d8102de05dc5bd8bc1154a040c01a83ab028616742c1806f015a02c470783a3079231ea01cc39f0006137401c404389ba0b3c5194041888236da01fc233063631d401cc4db099d000e09c852309de13741cf8233059e000c18d8c750022125c0b284c515820f446d840118f1a1e8c10e8778800704e429183ab0a3e13f427784dd073e08cc167803f00860114189804d154a000c61c857d0afe180c6b185bb00722f0417e816b05f631845bd8c770546091c008804118f20f341e38c7d0c7631ea01cc3ab0aa230e2001c039006a31e45bd83cd078e05ac63e8c7b0006)) (q (ReplayFast.packedGroup 6 0x1594024830900af0144001404985b6052c01680190056009437d8bbf0b520e941cc404597720642020c4d104d500f61ff801103ba037a011c0c10c15007e54481651779002e0058023065a158c1878145003e35342b0803d1bb2048402088b505ca1784316832b0632218a020c0490ac60c3c0a2801f1a9a158401e8dd9024201442b1830f0c32015c0a2804500821a0c34c4057881222ea024c563061e051400f8d4d0ac200f46ec81211aa6018c03685631aa6018c024830f028a007c6a68561007a3764090832b116a05141198863045622dc0a984e90f0a02e2024c563061e051400f8d4d0ac200f46ec812106f2012402b8077022211642608bcb095236ac6d284f30a6501de45d82e900cf014443240578092158c187856106f2051400f8d4d007a37640908057078e148202bc48708b20b942f1861708d622c2024c563061e15842638145003e353401e804906b60532024c563061e353400f8561007a37646a9846503a100f609a81ed08a23554238839100ce012200fc5610ac60c3c0a28d4d007a015c24d80631aa601e4420813503da01dc1e583c71bd6165445584350fe204740ee85ad0346024c00f816704e501e601e8563061e051402b849100f210d44548de1115501e66a68563061e158401e8057028a126c0318d53092201e445a8ad30bb101e60a2849b00c601e46ed83cd142d01e60a2849b00c6048408f816308a2376c3fa87ed0fee0de41e883c7079a10d45db8bc3156e13fc5734057807a133402b8d5300c610dc46540578ac600f42b0830f1a9a015c03c813503da01241e38deb086a22aa03cc145086a1fb408f8a1880af15842b1830f028a3534522807700f2015c090839303662e7a03ccd4d0ac60c3c2b08a4500ee05141e68ddb0242286203bc1ed0792012202bc0491bb6015c1228bdd180a031a024c0d103d900f601e8049007e230c2b1830f028a1fcc08f82e50bc218b427a83791bd622e2024c563061e353402484230d6e01e2024c563061e0514066813502420e4c0d98a14807b158c1878145007a01dc2b18461061e04d40a281230ac2353403f804900c501fe03f868700f101fe39c85e10c5a389436080799b520dbc19d8339040501de4578ad30bd101b624a8a1880931254230843306f62e9c5cf878517be35040a78143029900f63f988ad1c3a17843168e251185008e0058023065221c2011c563061e0514011813510ee048401e8039008b124450c403d8d460692011c563004615841878d4d007a378443c403d83da0f1c2c840238ac615841878d4d004607b4068850701fe21e2011c56300c6008c2b0830f028a00f40228dd910ee048424a8a77174e13c43e68bb10ac610dc2a28039172e0d7c2734045807a013c2b180630fd60c3c0a28d4d0092011402b8877092a03ac698845a80af11441238b26809310bc1bc8063073a21f40248dd910ed012624a8ddf0c1a0f0201ec56300c60c3c0a28ddb10ee048424a8b9f06fe21f2011c5610ac60c3c6a680230ac60c3c2b08785098e35dc3f58d4d028a0f2c02281ed1bb6048450680ef00ee121c22c887880471e142638d7700d21fac0a28063188a01fc71a807d0092051c52a80c1017e006c00c88770242092c0a78495027228340ad81eb172e2e7c102837f0045002e2b1830f1a9a0cb400585610a36015c036803d009601e403f8e3500fa051c2258a55017e006c00c814f0a5a02b401c834b02260c94711411388b2347c03180eb062a204a01ec5610a3602b401e40b994ca2e140b28199032a05f201ec03d00a208ca01ec03d09d2001a01ec5630072044c036830f002635342b0851b007a018c035849b14ee2ab41108533164e114405c403d8ac600e4089830f0026158428d8d4d074e143c01e8481029201ac24d846d15ea065408b8a9f09a62bc20a4c56302260c3c00985610a1e00f423f8d4d0072146c40781dd08e60d2c0e4814916e9044e6a68563061e158409a81810a0e044a036c563061e35342b0806d026a06042838563061e044e09a810d037e04c2036cd4d0ac60c3c2b0851b0226004c031806b02c201b453b4161892a37644b0411380c6004c622804b00fe38d403e8049028e112c060801b1c7a25840a9824b092a07ac1298b9680af002c2b0851b065a158c1878d4d19c6018c0368057188a012c03f8e3500fa012422580c10036054c12581eb04a62e5c5c883b91729015e2b08563061e044c296805708a237645b78bea81ff0434215405780da158428d80630ac60c3c09a805700d6281a02bc06d0ac60c3c09a85610226146c03187cf0ed20b942f1861701fe143c02b832b046503fe39a842108cd015e2b185610a36018c02b835503c614b428c80ff0e6a0de41a641138ac2146c056811282930d7c0ca850900ad044e6a68563061e15840368149026a146c089835f1abe07ec22e80bb1b72015a089c13500c605840c28da50176119408983b10a120b4c02b4185826a044403184a9090627e422e814f089a0ecc1f684d109aa2ea20b0c1350222018c2838481022612a40a7844d13f20fb40b0848d0f9d05265cc856280db158c187811d1bb238f2033c50717d500f60a6835f00cd002e6a685630c3215840058dd9061e06041e38db08017002c30c8561065a158c1878d4d026a08c40368111029235dc26383d3079601445e78a0d007a) (q (ReplayFast.packedGroup 6 0x9403f804f005201340bd803506fe009402f81070106021c0c588b8810f0094027805f068a00a41d586e30ac214840c58407117d020e13a81710fad0136027803500520dfc012805f009a041c0418279065e1d9a041c02906fe165a026c04f0592009402f8029068a0eac02686e3117e15842038520809b00a41bf83ab00420c9c0264035809e00d4027802906fe2b5427a405f80be0d14043802906fe2b5418284fa80bf257402f8908809f013c44b8025116200a421288b900520eac056404f805200941d58083009e25744a18425015a00e2027c029009e089400584690f79020e01280831bce250a041c029009e08941bf80d6804b01440418025013a1e24005805f0f7902766f382cf060a379c043878a8107009401480130ac6379c4a1887905920144167830504662b5427d8c7f06f20ef423c817515490096005802505fe250c01480390936020c01ac2c5014900962b1800b0b4e009418582ff112e00a445c849b01060144043402585fe054401a802480d7002c1884035805201ac01a82251a9a01444e382cf0466021c24d8c7e811302542da402980a200a2042c8c119c627fa014c029010a000a014c029010a022404dc325136d022604483050c51022645d8e1b122d00a6042894f12de21e4044802912ae026c04e8038814b24dc19388d6813b1bb40d2409b92860b2429e4029811225bc43c8029102a024e19780028053250c16481290072156c32b85fb00520d42044c96f01b225aa043c9e50fba23da042c051010a235c48b800b10ca0b440bf88f6810b002c11982cf13ca02145518ad5128502164f2853b117604dc44b4083886e2aa2040c3ab0b7d01fe4ae88b1009f27ac112804f0c5227b2027c9eb0316002c4e1404980921f04192816e80931f6c3f28013009e1f2403f87d50702165c2c28329009101fe03f871302ed01fe3b6804f013e1f840098de1023a16b42d981550149013e47f87e6808b18fc0fa400983f6072a000c051001200041a2806c8013002402283250dc200046c686a8808b0c9438840098dca013c36782850e4d0006000807f0d5a000403f86e500a21b3c04182868003014400086cd00a2000434d808900a2000400480810da90026000808900a2011417f86d0800302240418087012602740ec81df0d7a000404d85ae80030224042808300021ad439586a08003022400080850106027c0d08008813b0b140448721010a020c2d5819e8127024c10e82210de5024e04980890582020c043827f0bb616c46e48039013e1baa049c2c50106021c15d408980a2000404180870d161a3c0448685043a0aea044c00100fe1a44028868b05821a12022c08501060112040cdc903be16c42fc86d8809f0c9c38540458e5604942d6400989ce11e4239804f1a4a138c18f83f480030004380800100121b7400083270e310026000807f0e5a020c043809301361782000c07f01720ca41978081010a021c022873d011200042b685690d8a0ddc04e8c1d00120d0c2a0827b17f2384423a8085010e106c05e8c19181e134c39182c50da900261a08008813b14a411c4009810203541758085010e11d4608823501da03c417d82f909150006004856b01120cbc02280bb08ea1cf40408085010e372c26583fd1b6206bc5fc8001013a17141708d36813b1474081809d07c90006043808508ea1cf46e583fd182615ac3718d77151e000429280bd1676303c52780f302be2d7a000c087010a304423a80ab016e02cc05a85c507ce34fc69b82f7182a0eec31b84d700010026044832f008a02ec23a873d0102075c00484c307d216f469b809d059a0b82004c045065e02242b380bb08ea1cf40c980090166021404384c307fa304c0d7840517f20fec0d88c1916be049c60d40bb8e7a021404182b1047214ac294856b03ae2f9411d84a3013a2c2c58c847b0a320d745884089808a0cbc04482390a5215a42b5832317c902260d48083010e283a022c32f008a06a405d832f010a02240438c1704720acc1388089010a021c60b832f017618841068c0704360ac46058239008a159c61681af017a2ffc61082531856134435e40bb865e01140428089010e15ac05d8c1718460ac411c826d04de302c10681af017a301c5ff8c2104a60d1c35640bb865e06a4022c0890106021c59783f5047201142b6856b023209bc31e4045810602240438b2f07ea18840158044817302040d2409b84ca1bda03fc07f00161d2a049c7250d9101fe0058dcd0e3101e628689d480ef036413a806d8aae000a024c7bb024626c2021c3670d1100b618b8cf2804b002c702401f8262006622e814b090a12e400c801f02962efc1e38049026a0e3407380250ac201b2012c14b177e0b6c0158337060e089c2b54019803e052c5df83c7078a11746c580490086052c5df845d00320b6c0158337060e089c5f881fb0859006622e814b005a0064012802b167607541aa809a8087052c015845d1b160b6c03b8561008501de0fe8b3b029611746c5802b177e0b6c183809b044e10b2036c1e10529007e05d8049005a117c0a58bbf064201b422e82db169a0c1c03c814b05b62efc22e8321169a0c1c108801900fa01b403b8709003e051203cc3571b0204540fe407786aa158418d401f88de12bc00f406d88ba0b6c5a683f0809300b4012802b0df611940a58bbf078e) (ReplayFast.packedGroup 6 0x10d404d88a919c62552021c009006900b6115888e803b002452d400b8016000e04a801d0006007403b808500da01ac161821d002e0b8c074812f0bc10076193801d002e01dc074806b06560214112808902760112001c3250005007e024856c801301446ec82a5003e002400e808d023a018c17f807c801336c4004802d07f21144024805a805b002404682ff088d00260168009003e01446ec811d011a36c4047837908a22dc400e8065080607e406582dd01660212004c01f00120c5c0218cf2805b00b4021c01f011a148a016c08d005a37646d88d170086343c0fb852715e500b600f8009005902362288009011a014400f8003074a14046dc87cb00c9023600f80510a3e007c0498233144d007e00f8dd880af087c552401f8016002470284510ac605ac0248484801311440048dd900ae36c4371801f065202444dd84511bb2015c6d880090dc6007c0468329127a0246095805300a20aa41f08389019902366ec80571b6201441bc86e3003e04740338301014e0ba442d4009811a02440044057815a015a059c2e900d901f603e82e9007102b60248e30815715a42b685350662151a039c3ab00e501be1d5806e80eb0eac03a408b8756022a031c43700c502a62468062801312b400440a783120022052c4590011028e1b884aa80830764020401f80a6007a050c0170401027e12985fe813723fc0044099826a07f41f78e3d16e9025600488ff00c901262618008803b00740244093803a0372045c01d0941022600e8994810b007449f407d803a248203bc01d135101b600e88f280d700744494065803a01244648ce3000d018616488e0803b014400e405b894e0022024c05b009225f40328855023e01b44e981db0b5a06740c1806680b701846a4806d002e124c42a8a0500b627a421a806b088e01444928a21012a029c509406b80c2215402d89e900a21144492838f012a02a40048a1117320262030c9f700c20c9c4de406180c2019442a406192fa049402d89e9002e281403689d3124a16b4044405b8eb606943ad800900d6016c6aa8453026637ac0308b71011e150c0f881790751016e4fb806d00d6124c42a897d00b607a2036c9bd1b9a0022035c7131379019603289bc80cf07a400440658e26002202dc1830ebd012e1158014807b05d471a4025869a0f540314017813e002601e80170012272200bc01712d600260128008802f00240128016805307bc1648e2c802f0d1400b88bb05920cbc45d82cf122e08cc29d400980a2000c004808512dd005e00b804b00521d340d24029802e016c01483ab1b5212e432d8331038e14d42178a81154e0b24033405b807a1c7c0d28016809f0dfc031404b80a200f40364017802e00f44c78017009620ac014843709be222a025c0e9002f005c025802513f1012e01e8017004a272400b802907560094025818d12d6077c21b804f09be22f2027c9fd1176019404e8916802f012c01e804f002e272a027c029007a005c4fd81df086e181c16283271235012e01e804b002e212a025c025109100f6004800b0135005e05080170ab6195c2fd805105fe10ec01e40358096005c4fb804f006a01aa027c0170ac627da025c01713ee012c6a6808680970d1445a82c90096131411984d8806b005c4fb8961006a018c2b18d53061a22d44f989890a620da2025c327135d00d600b89f71bce021c4b083ab0ac2158c18688b50a4227d429c856b06621f14058890c8033006400b803500b6280201ac00b003300640438007031622da00cc0070032178431684f7044a0fdc19388908033001c00c8125087100661728006802f006400b8009009600d401f8087116a04a442140358096013c00c8017006a03a4330882e806b00242ab8034809f005c01c80090032012c43e8961084e028c4a3404b8032028201ec427051a251a01ac3270005006600485570125005e00b832f013e0024014855b0c9a006401a803d1c5e245a01ec009013e156c275838b139100d604f80348033002404f80190ab500d62e88942803b00240364019810e0e2c4844017802e039a004c32d014a00241d5802880130cac004844301b202944da4009814a03644b5800901b202ac5f0801d003235bc6a7811d01be19846ec84c48033036400c8038803b018c2ab8639075e11442388dd9043215d408e813d0bde05a40274019923a156432685dd15b500260558be11c622c7403b8019003a00d4004803d0642127a01ec23318ba00f464c4035866e07cc1848034803b2f8420e804b003a018c521830907c601f419f404b80c62f8405581f30752290c184808b00960e12045c06317c207cc05583a90369006620e8293055e2c74319807703e602ac5f08063003200bc1d4808a80330a4c58e863300ee07cc0558be100c60c9400c801d07520a4c15781f30117357407b81b480330a4c1578b1d0c6601dc19b81f301562f84052818f04da0b641f080c90736357407b811b0032079203bcb1d17c2018c03b8499011502ae05280d901560cd44da40ab81b202942b5853913f902962618dcd014a02ac05f812d083902ae3578b07050502966e680d9137502763928def1af9021e4a0889519c62712041c40d124d01de36b80770ea1016e6e685428003000402d407f800217f202fc0010c85013e6768ad9076e0412026c4a5049900d62e98360804b)))) (q (q (ReplayFast.packedGroup 6 0x23c019c03300d61a64040403d864e21c2019c0510012005c0448037005e215c43382d5008a1fa4194885a805f0b143c5401b839e007c02480a70129006600f804900ce15b418e80948017022c0324005802e019401e800b001200cc044805901ea01bc046809f012e022c0b98093000a0064414400580b203a4054801b004a143c002401b97ea092c002400b80ca0024017808b002e0c9c0328089011a00cc02c80f50036015c036805900160ffc047806305aa013466e8125004d002e02c804b010a002c027802080db1fa406f80b30095015e00c880080370194044809f011a00cc02c80f503b21d9403a801b0496015c03f8077013a01b202bc05900ae024403180a91489024601c8ad31185015e11982c308da012c05483fe809708cc01b8057009500be017806480af015c63f403d834e019a019c08900b234c4019850b0ad100ce032808900b234c422d808b01fa0282017c033003f019400f82fb009234cc0328049014a00f2015c1870121009e16282c910ad006e04485210112009c015801b02da02bc124802f00ca028c28c85670a9d00be0578249003600bc0138269005605b4183855508fa15b2057c0a5004e006c05f802f09da08fc02480948147030c060802f004e006c05a813f015e15a411f80a280b71484044400580c60012026c009000100f62b682f30aa9000602d80650002013450b803d0112206c0128033016b142c2b4856b074e0bcc051405b8002013450b80b500ca00f401284c900b502d6000804d142e002440d405580aa323c12c825519ba32ec5fa8d6c809b285c032816b0099011e0dc81c515e100060008a090012285c0328175008e042404483cb177d002e00587be8133002c04c406180160182059c00b091d020e00580828163002c058401580160052050c00b014102be005852e815b002c06940ab80160afa04fc00b05ad025e00584ba812b002c56b409380162a5a048c00b0385023e00584ce8007354c001408d8016192a045c30d0005021e00588328103002c44d407f8016021a03cc00b106101d600581fe80e3002c4e6406f801607f2035c00b10e501a6005894680bf002c4e840598a36000a029c00b130900de00582ce8067002c18840318016233a00ec00b11f500460058882801f002c4c8400d8016264a000c0030ac2000c0008a1700ca146c006800f061a28b410582fd003a31f4018815500210076155801d049900c666e815d17ad003e001800b0a360194188815102d605cc0188ca5179a30fc6c282cf01c200cc1078009001e00dc037857d0afe088c2c480ab01c2014c0d88c4c80a709d459680970326065c6068327021500ce0058ca5059e09d4070810f00a60a3c59680090066079c03781931bf1014e0058ca5059e0384007803700de15f42e6828900a60c9c1564053996209d464d8207051500c6001851b00b208dc10582130a7e2edc15b825118fa2f5c0728ce1052e00dc387806f0afa01fc209841919b60dd466f400f98ce08dc63e400d8002285c00680310006095428d800f157a01060de892c801f000c0058065061a004c0048157008231f4067800e8097002c167823318f900c600682550002012a006c001001a00c4025c7051c5900c655e887c801b002c0328037040a00342dc85731ac615fc035807102a202bc6b3400d840a00dc000800d0a9a396c31f400d801608b413a82cf14710006071800104ae003401b8205006201c42be857f1ac615cc029800b05d6285c032831102d605cc025809f040a00dc12b829b045a0b9450d8a210bc2017c2bd86c680a7002c117827509b900360048001142e0034001825700ca0c340a2813502ae06b4007404180060194186806902ae1384647815d178a04242408b39004900360048001142e002c03285ef062205cc046800b01c6095c032831102a201d42c186010afa358c111829b00b2323c5e28c35037606dc643807f1ae2022c00680410486159c29b8c94809b012405284848063095c071803701020902007cc8f02ca30d2000c0090006285c032808f012200040158a5b108a0c34007800b06f20cbc26e83df0705003e00182591926319c28d82b88003000c50b809100a6023c07182bd00ca003c12c8c9318ce146c1e380791ab2084c10a824f191e2ff4643829906d60bac17e804d178a04040ae81c10001003e0018a170122023c018851b078e0ccc02980e300ca319c65d8cb5006e01c42be857f0446162404a815102d605cc5e68c3f036e35c40078101081e0a0465c4031942e0244029808f01c60af403480650126319c13b803700e215f42bf82230b1202540b5817307b22f3461f8367006202ae0808140812b051409a8b39032604246c88bcd165a05640d58c3e81270ccc0018a1700a601a40328093061a092c1ec80c506ce145408680308127002c50b806506220cf417a82f90a2615aa048c06907b6000c048851b066628b2048c00300d2285c52d83db0a36019418680da811f285c046c20f00e61442044c5610005021600584dc80fb0064421407780321fba039c32f0465001667d8cdd19762e9c5788bef06e60012036c019102501ae01b807280cb158c001405b8752002431b404583be0b8c2ef85e30662188c10b856c806b06e453b4019806a006400b803e8033002c0438019008a137c4448049015629241938c02808b) (ReplayFast.packedGroup 4 0x25e2002c017002600141e7807b088e008c07c4005802600c41648027000a00e4031802b19b90016010801512f200145cd4013804200544bc800500662e6c0048033002a00844bc8089004a142c002803900c6011c0008013023a30942b44033802a00844bc8089004a143c0138031059210bc00b8039015a00ec23680731031009601380310592005c01c8063004a02b451d40258012009c0238af1004a004c0058054802b007c01084fd00820054013c0090042005c0448039006625e401382d5064e24ea019c009000602a44b0402784ea00dc01080310592007c27e82b9008228a2010c0090042014401b80890062005c01c82d5044200ba010c089004201640288037046600c40138c7f003e0ae4110805d194e08f446e40218066013c00b8021007100ce0048051006e00c4200802f11a900c6019800300d601440188069052218c42e5808f0586096c00f8082806701a4004806b00fe013c0288031015613ec222863f0c62172c1198037058631fc12f821f0a99005615c8a2e800f0044003803d10ad001e008800910fa0054035887715aa001c712809b10e900b60548a3a8033113400c40118012004400b8033011201440228683005a0ca406f81250ae2385c16282d4805b00b45fd4045801201dc1948888802301141938010808b)) (q (ReplayFast.packedGroup 3 0x3403e80a9002e2132007c0090002003403e8005000e0b2439c85e10bba15ec2f987031ae9003600b80050002001c112800d001200fc0318028801b013c27c4001800a00440048089000201fc00e800f009e016400c8329001900660048089000201fc007804f00b200740028087024a0c02007c005108e0006004801700e2007402f808900b2018c03f8005001e01e409280190001003e194800e803b014400f8007000a00742988005006e005410e802f00a500760048017011200dc003801d11ca018416a8a3a803b001c27e82b9006e005400e823d059228a200ac0050027338c0034005800e008400a80050006) (q (ReplayFast.packedGroup 2 0x2600f801700b6001c0058009000a0004671800d001e02c42188037005a0ffa007c32913750036002800719c60cbc0008431046600dc512400b800a004c021400980120224006805b000e0004164800f00220064010800b1c7a1da409a809901f600d2010c0b110a5006601b823301be31fa008c009001e) (ReplayFast.packedGroup 0 0x48003003a000400280150086005c5018007059215c4428801b00cd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18490 : (runProg 6 (evenMask 217) (s18490,get4 s18490 0) p18490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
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
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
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
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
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
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h84 h90 h94 h107 h108 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s18490 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4927,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z809,(R (R Z5833 u45 45) u53 53),Z809,Z809⟩,⟨(R (R Z1971 u110 110) u118 118),Z7302,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3633⟩,⟨⟨Z194,(R (R Z5096 u84 84) u114 114),Z194,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6754 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u107 Z2233 107),(R Z7520 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z4030⟩,⟨⟨Z387,(R Z5250 u45 45),Z387,Z387⟩,⟨(R Z1390 u123 123),Z6909,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z7799 u108 108),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,(R Z4307 u90 90)⟩,⟨⟨(R Z598 u108 108),(R (R Z5413 u53 53) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1729,Z7088,Z1729,Z1729⟩,Z3353,(R Z4770 u29 29)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4956,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R u61 Z6331 61),Z877,Z877⟩,⟨(R u71 Z2013 71),Z7347,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3760⟩,⟨⟨Z294,(R Z5128 u84 84),Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z6791 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2267 u43 43),Z7580,(R Z2267 u43 43),(R Z2267 u43 43)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z453,Z5296,Z453,Z453⟩,⟨Z1484,Z6939,Z1484,Z1484⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),Z4442⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5527 u29 29),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,Z7153,Z1788,Z1788⟩,Z3430,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5013 u45 45),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z938,Z938⟩,⟨Z2067,(R Z7419 u108 108),Z2067,Z2067⟩,Z3828⟩,⟨⟨(R u71 Z321 71),(R (R Z5170 u45 45) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R Z6829 u28 28),Z1193,Z1193⟩,⟨(R u107 Z2438 107),Z7636,(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R (R Z4168 u84 84) u114 114)⟩,⟨⟨(R Z515 u43 43),(R Z5342 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u127 Z1598 127),Z7017,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 Z2869 127),Z4570⟩,⟨⟨(R u7 Z722 7),(R Z5594 u53 53),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1839 u52 52),Z7204,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3500,Z4836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5062 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z6732,Z1023,Z1023⟩,⟨Z2136,Z7490,Z2136,Z2136⟩,Z3895⟩,⟨⟨(R u7 Z339 7),Z5209,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u90 90),Z6858,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7726,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,(R (R Z4259 u29 29) u90 90)⟩,⟨⟨Z559,(R (R Z5376 u90 90) u114 114),Z559,Z559⟩,⟨(R Z1657 u128 128),Z7060,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z4736⟩,⟨⟨Z777,(R Z5687 u114 114),Z777,Z777⟩,⟨Z1903,(R (R Z7253 u28 28) u108 108),Z1903,Z1903⟩,Z3568,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4937 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R u61 Z6011 61),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z7320,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3647⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5105 u29 29) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1104 94),(R Z6762 u52 52),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7547,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z4054⟩,⟨⟨(R u65 Z415 65),(R Z5269 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1426,Z6918,Z1426,Z1426⟩,⟨Z2643,(R Z7812 u108 108),Z2643,Z2643⟩,(R Z4346 u114 114)⟩,⟨⟨Z635,(R Z5467 u114 114),Z635,Z635⟩,⟨Z1740,Z7098,Z1740,Z1740⟩,Z3373,(R Z4776 u45 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4969 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z881,(R u61 Z6407 61),Z881,Z881⟩,⟨(R u71 Z2021 71),(R Z7379 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3776⟩,⟨⟨Z298,(R Z5138 u84 84),Z298,Z298⟩,⟨(R u71 Z1158 71),Z6799,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7586 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z4135 u29 29) u84 84)⟩,⟨⟨Z470,(R Z5317 u90 90),Z470,Z470⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6957 u52 52),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2761,Z4450⟩,⟨⟨(R u94 Z686 94),(R Z5540 u29 29),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1814,Z7164,Z1814,Z1814⟩,Z3447,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5030 u45 45) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z6713,Z958,Z958⟩,⟨(R Z2079 u120 120),(R Z7446 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3832⟩,⟨⟨(R u71 Z327 71),(R (R Z5188 u53 53) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1200 56),Z6834,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7689 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u107 Z529 107),(R Z5347 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7032 u52 52) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4642 u45 45)⟩,⟨⟨(R u71 Z739 71),(R (R Z5626 u45 45) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1850,Z7216,Z1850,Z1850⟩,Z3512,Z4857⟩⟩,⟨⟨⟨Z141,(R (R Z5067 u84 84) u114 114),Z141,Z141⟩,⟨Z1058,Z6736,Z1058,Z1058⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z7497 u108 108),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3982⟩,⟨⟨(R u7 Z343 7),(R Z5223 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6865 u108 108),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2544 121),(R Z7749 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4274 u90 90)⟩,⟨⟨Z574,(R (R Z5390 u45 45) u90 90),Z574,Z574⟩,⟨(R u65 Z1692 65),Z7068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z4745 u114 114)⟩,⟨⟨Z783,(R Z5741 u114 114),Z783,Z783⟩,⟨Z1921,(R Z7274 u108 108),Z1921,Z1921⟩,Z3575,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4941 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R u61 (R Z6063 u28 28) 61),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),(R Z7333 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3677⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5111 u29 29) u53 53) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1116 94),Z6768,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2255,Z7558,Z2255,Z2255⟩,Z4071⟩,⟨⟨(R u65 Z424 65),(R Z5273 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6925,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2651,(R (R Z7828 u52 52) u108 108),Z2651,Z2651⟩,(R (R Z4399 u29 29) u114 114)⟩,⟨⟨Z651,(R (R Z5515 u29 29) u114 114),Z651,Z651⟩,⟨Z1756,Z7120,Z1756,Z1756⟩,Z3385,Z4782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4985 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R u61 (R Z6443 u52 52) 61),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 Z2038 56),Z7398,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3783⟩,⟨⟨(R u7 Z306 7),(R (R Z5149 u45 45) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z6807,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,Z7600,Z2401,Z2401⟩,(R Z4146 u84 84)⟩,⟨⟨(R Z487 u90 90),(R (R Z5328 u29 29) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1553,(R Z6980 u52 52),Z1553,Z1553⟩,(R (R Z2769 u118 118) u125 125),(R Z4481 u45 45)⟩,⟨⟨(R u94 Z695 94),(R Z5549 u29 29),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1822,(R Z7169 u108 108),Z1822,Z1822⟩,Z3456,(R Z4815 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5042 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),Z6718,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7463,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3861⟩,⟨⟨(R u71 Z331 71),(R Z5196 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6840 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2461,Z7698,Z2461,Z2461⟩,Z4215⟩,⟨⟨Z546,(R Z5356 u90 90),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7040,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2962 121),(R Z4652 u114 114)⟩,⟨⟨(R u71 Z746 71),(R Z5638 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1860,Z7231,Z1860,Z1860⟩,Z3521,Z4863⟩⟩,⟨⟨⟨Z164,(R (R (R Z5074 u29 29) u84 84) u90 90),Z164,Z164⟩,⟨Z1073,Z6740,Z1073,Z1073⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7505,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R Z3994 u29 29)⟩,⟨⟨(R u71 Z363 71),(R (R Z5231 u29 29) u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z6874 u108 108),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2551 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨Z580,(R (R Z5397 u90 90) u114 114),Z580,Z580⟩,⟨(R u65 Z1700 65),Z7075,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3317,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z800,(R Z5770 u53 53),Z800,Z800⟩,⟨Z1928,(R Z7287 u108 108),Z1928,Z1928⟩,Z3614,(R (R Z4913 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4946 u90 90) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R u61 Z6155 61) u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z7338,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3715⟩,⟨⟨Z269,(R Z5120 u84 84),Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z6783 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2259,(R (R Z7562 u52 52) u108 108),Z2259,Z2259⟩,(R Z4122 u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5288 u45 45) u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1445 u84 84),Z6931,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2665 u123 123),(R Z7845 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4415 u29 29)⟩,⟨⟨Z657,(R Z5522 u29 29),Z657,Z657⟩,⟨(R Z1762 u114 114),(R (R Z7133 u28 28) u108 108),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z3424,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u61 Z6515 61),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u56 Z2050 56),Z7408,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3789⟩,⟨⟨(R u7 Z316 7),(R (R Z5165 u45 45) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z6814 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7618,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,(R (R Z4158 u45 45) u84 84)⟩,⟨⟨(R Z491 u90 90),(R (R Z5333 u29 29) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 Z1588 127),(R Z6994 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 Z2862 127),(R Z4530 u114 114)⟩,⟨⟨(R u7 Z713 7),(R (R Z5566 u29 29) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,Z7195,Z1829,Z1829⟩,Z3488,(R (R Z4822 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z6725,Z982,Z982⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7479 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3866⟩,⟨⟨(R u7 Z335 7),(R Z5201 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z6846 u28 28) u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7714 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4230 u114 114)⟩,⟨⟨Z551,(R Z5366 u90 90),Z551,Z551⟩,⟨(R u94 Z1643 94),(R Z7049 u108 108),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z4674 u114 114)⟩,⟨⟨Z758,(R Z5680 u45 45),Z758,Z758⟩,⟨(R Z1869 u108 108),(R Z7244 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3531,(R (R Z4879 u45 45) u53 53)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5080 u45 45) u84 84) u90 90),Z189,Z189⟩,⟨Z1079,Z6749,Z1079,Z1079⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7514,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z4010⟩,⟨⟨(R u71 Z367 71),Z5240,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z6887,Z1372,Z1372⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7778 u108 108),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R (R Z4297 u53 53) u90 90)⟩,⟨⟨Z593,(R (R Z5403 u90 90) u114 114),Z593,Z593⟩,⟨Z1712,Z7083,Z1712,Z1712⟩,Z3333,(R (R Z4762 u84 84) u114 114)⟩,⟨⟨Z805,(R (R Z5817 u45 45) u114 114),Z805,Z805⟩,⟨Z1951,Z7295,Z1951,Z1951⟩,Z3618,(R (R Z4917 u53 53) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4929 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z810,(R Z5838 u114 114),Z810,Z810⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7303 u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3642⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5102 u29 29) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6756,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7526 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z5252 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u123 123),Z6910,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z7801 u52 52),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,Z4318⟩,⟨⟨Z599,(R Z5419 u29 29),Z599,Z599⟩,⟨Z1734,Z7090,Z1734,Z1734⟩,Z3355,Z4771⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4966 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,(R (R u61 Z6335 61) u108 108),Z878,Z878⟩,⟨(R u71 Z2016 71),Z7364,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3762⟩,⟨⟨Z295,(R (R Z5130 u45 45) u84 84),Z295,Z295⟩,⟨(R u7 Z1146 7),Z6793,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2332,Z7581,Z2332,Z2332⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z456,(R Z5298 u114 114),Z456,Z456⟩,⟨Z1487,Z6941,Z1487,Z1487⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z4443⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5528 u29 29) u53 53),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1790 u43 43),(R Z7154 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3443,(R (R Z4793 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5015 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R u61 (R (R Z6563 u28 28) u52 52) 61),Z940,Z940⟩,⟨Z2071,Z7437,Z2071,Z2071⟩,Z3829⟩,⟨⟨(R u71 Z322 71),(R (R Z5172 u84 84) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1195 56),Z6830,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7641 u52 52),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z517 u43 43),(R (R Z5344 u45 45) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1600,(R Z7018 u108 108),Z1600,Z1600⟩,(R Z2874 u120 120),(R Z4576 u53 53)⟩,⟨⟨(R u7 Z723 7),(R Z5609 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u52 52),Z7208,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3501,Z4839⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5063 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),Z6733,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2151,(R Z7491 u28 28),Z2151,Z2151⟩,Z3915⟩,⟨⟨(R u7 Z340 7),Z5212,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z6859 u108 108),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7727 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,(R Z4262 u90 90)⟩,⟨⟨Z561,(R Z5377 u90 90),Z561,Z561⟩,⟨(R u1 Z1663 1),Z7061,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z4737 u29 29)⟩,⟨⟨Z778,(R (R Z5694 u53 53) u114 114),Z778,Z778⟩,⟨Z1905,Z7266,Z1905,Z1905⟩,Z3569,(R (R Z4890 u53 53) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4938 u29 29) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R u61 Z6015 61) u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z7326,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3651⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5107 u29 29) u45 45) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z6764,Z1105,Z1105⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7548 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z4055⟩,⟨⟨(R u65 Z418 65),Z5270,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z6919,Z1427,Z1427⟩,⟨Z2645,(R (R Z7813 u52 52) u108 108),Z2645,Z2645⟩,(R Z4371 u29 29)⟩,⟨⟨Z646,(R Z5509 u29 29),Z646,Z646⟩,⟨Z1743,Z7099,Z1743,Z1743⟩,Z3375,Z4777⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4971 u29 29) u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R u61 (R Z6411 u28 28) 61),Z882,Z882⟩,⟨(R u71 Z2022 71),(R Z7384 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3778⟩,⟨⟨(R u7 Z302 7),(R (R Z5140 u45 45) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),Z6801,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7587,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z4138 u84 84)⟩,⟨⟨Z473,(R Z5320 u90 90),Z473,Z473⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6964,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2764,Z4451⟩,⟨⟨Z689,(R (R Z5543 u29 29) u45 45),Z689,Z689⟩,⟨Z1818,(R Z7165 u52 52),Z1818,Z1818⟩,Z3452,Z4803⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5034 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),Z6714,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2080 u120 120),(R Z7448 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3854⟩,⟨⟨(R u71 Z328 71),(R Z5193 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1201 56),(R Z6835 u108 108),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7690 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,(R Z4190 u90 90)⟩,⟨⟨(R u107 Z535 107),(R (R Z5348 u53 53) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7037,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z4643 u45 45)⟩,⟨⟨(R u71 Z740 71),(R Z5630 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1854,Z7220,Z1854,Z1854⟩,Z3515,(R Z4860 u45 45)⟩⟩,⟨⟨⟨Z161,(R (R Z5069 u53 53) u84 84),Z161,Z161⟩,⟨Z1064,Z6737,Z1064,Z1064⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z7499 u52 52),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u7 Z344 7),(R Z5225 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z6867 u52 52),Z1341,Z1341⟩,⟨(R u121 Z2547 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4283 u45 45) u90 90)⟩,⟨⟨Z575,(R (R (R Z5391 u45 45) u90 90) u114 114),Z575,Z575⟩,⟨(R u65 Z1694 65),Z7069,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z4746⟩,⟨⟨Z791,(R (R Z5762 u45 45) u114 114),Z791,Z791⟩,⟨Z1923,Z7275,Z1923,Z1923⟩,Z3610,(R (R Z4905 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4942 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R u61 Z6083 61),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z7335,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3691⟩,⟨⟨Z247,(R (R Z5113 u29 29) u84 84),Z247,Z247⟩,⟨(R u94 Z1119 94),Z6779,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2256,(R Z7559 u52 52),Z2256,Z2256⟩,Z4082⟩,⟨⟨(R u65 Z427 65),Z5275,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6926,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2652,(R Z7837 u108 108),Z2652,Z2652⟩,(R Z4403 u29 29)⟩,⟨⟨Z652,(R Z5516 u29 29),Z652,Z652⟩,⟨(R Z1759 u114 114),Z7121,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3386,(R Z4784 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4986,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u61 (R Z6495 u28 28) 61),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u56 Z2042 56),Z7400,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3784⟩,⟨⟨(R u7 Z308 7),(R Z5150 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z6808 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2428 107),(R Z7601 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,(R Z4150 u84 84)⟩,⟨⟨Z488,(R (R Z5329 u29 29) u90 90),Z488,Z488⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z6982 u28 28),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R (R Z2770 u118 118) u125 125),(R Z4483 u45 45)⟩,⟨⟨(R Z700 u110 110),(R (R Z5559 u29 29) u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1823,Z7176,Z1823,Z1823⟩,Z3470,(R Z4816 u29 29)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5043 u53 53) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z6720,Z971,Z971⟩,⟨(R u121 Z2115 121),Z7469,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3862⟩,⟨⟨(R u71 Z332 71),(R Z5197 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6841 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2463,Z7705,Z2463,Z2463⟩,Z4226⟩,⟨⟨Z547,(R (R Z5359 u53 53) u90 90),Z547,Z547⟩,⟨(R u94 Z1633 94),Z7042,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u121 Z2963 121),Z4654⟩,⟨⟨(R u71 Z748 71),(R Z5641 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1863,Z7240,Z1863,Z1863⟩,Z3522,(R Z4864 u53 53)⟩⟩,⟨⟨⟨Z165,(R (R Z5075 u84 84) u90 90),Z165,Z165⟩,⟨Z1074,Z6741,Z1074,Z1074⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7510 u52 52),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3998⟩,⟨⟨(R u71 Z364 71),(R Z5233 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z6876 u52 52),Z1368,Z1368⟩,⟨(R Z2556 u114 114),(R (R Z7761 u28 28) u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨Z584,(R Z5398 u90 90),Z584,Z584⟩,⟨(R u65 Z1701 65),Z7077,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3319,(R (R Z4754 u29 29) u84 84)⟩,⟨⟨Z802,(R Z5774 u114 114),Z802,Z802⟩,⟨Z1931,(R (R Z7288 u52 52) u108 108),Z1931,Z1931⟩,Z3615,(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4947 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R u61 Z6215 61),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R Z7339 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3729⟩,⟨⟨Z270,(R (R Z5121 u84 84) u114 114),Z270,Z270⟩,⟨(R u7 Z1135 7),Z6786,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2260,Z7573,Z2260,Z2260⟩,(R Z4123 u84 84)⟩,⟨⟨Z436,(R Z5290 u45 45),Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),Z6932,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2700,Z4422⟩,⟨⟨Z663,(R (R Z5524 u29 29) u45 45),Z663,Z663⟩,⟨(R Z1764 u114 114),Z7145,(R Z1764 u114 114),(R Z1764 u114 114)⟩,Z3425,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4994 u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R u61 Z6519 61) u108 108),Z917,Z917⟩,⟨Z2052,Z7412,Z2052,Z2052⟩,Z3823⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5166 u45 45) u84 84) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z6815,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2434 107),(R Z7623 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5334 u29 29) u90 90) u114 114),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u127 Z1589 127),(R (R Z6997 u28 28) u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u127 Z2865 127),(R Z4558 u45 45)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5573 u29 29) u53 53) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R Z7198 u108 108),Z1831,Z1831⟩,Z3489,(R Z4824 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5059 u29 29) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z6726,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7481 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3868⟩,⟨⟨(R u7 Z336 7),(R (R Z5202 u90 90) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z6852 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2479 u64 64),Z7718,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z4235⟩,⟨⟨Z553,(R (R Z5367 u90 90) u114 114),Z553,Z553⟩,⟨(R u94 Z1644 94),Z7054,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4688 u114 114)⟩,⟨⟨Z770,(R Z5682 u45 45),Z770,Z770⟩,⟨(R Z1870 u108 108),Z7247,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3533,(R Z4881 u45 45)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5081 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,Z6750,Z1082,Z1082⟩,⟨(R u107 Z2226 107),Z7515,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z4018 u45 45)⟩,⟨⟨(R u71 Z368 71),(R Z5241 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,Z6888,Z1373,Z1373⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7787 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4298 u53 53) u90 90)⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5404 u53 53) u90 90) u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1723,Z7084,Z1723,Z1723⟩,Z3335,(R (R Z4764 u53 53) u84 84)⟩,⟨⟨Z806,(R Z5821 u45 45),Z806,Z806⟩,⟨Z1954,Z7299,Z1954,Z1954⟩,Z3619,(R Z4921 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4931 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5841 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7313,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3644⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5103 u29 29) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6759,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7532,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u1 Z392 1),Z5256,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u123 123),Z6911,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z7808 u108 108),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,Z4330⟩,⟨⟨(R Z620 u29 29),(R Z5437 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1735,(R Z7091 u108 108),Z1735,Z1735⟩,Z3357,Z4772⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4967 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R u61 Z6359 61),Z879,Z879⟩,⟨(R u71 Z2018 71),Z7370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3763⟩,⟨⟨Z296,(R (R Z5132 u84 84) u114 114),Z296,Z296⟩,⟨(R u7 Z1148 7),Z6795,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2334,Z7583,Z2334,Z2334⟩,(R Z4130 u84 84)⟩,⟨⟨Z459,(R Z5301 u114 114),Z459,Z459⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6942 u108 108),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2757,(R Z4446 u114 114)⟩,⟨⟨Z679,(R Z5530 u29 29),Z679,Z679⟩,⟨(R u107 Z1799 107),Z7155,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z3445,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5016,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R (R u61 Z6675 61) u108 108),Z941,Z941⟩,⟨Z2074,Z7439,Z2074,Z2074⟩,Z3830⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5179 u53 53) u84 84) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1197 56),Z6831,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u127 Z2441 127),Z7668,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4171 u84 84)⟩,⟨⟨(R Z518 u43 43),(R Z5345 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1606,Z7019,Z1606,Z1606⟩,(R u56 Z2888 56),Z4582⟩,⟨⟨(R u7 Z725 7),(R Z5611 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1845,Z7210,Z1845,Z1845⟩,Z3505,Z4842⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5065 u45 45) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z6734,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z7494,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3974⟩,⟨⟨(R u7 Z341 7),Z5215,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z6861 u52 52),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7728 u52 52) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,(R Z4263 u90 90)⟩,⟨⟨Z564,(R (R Z5378 u53 53) u90 90),Z564,Z564⟩,⟨(R u1 Z1672 1),Z7063,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),Z4739⟩,⟨⟨Z779,(R Z5696 u114 114),Z779,Z779⟩,⟨Z1919,Z7267,Z1919,Z1919⟩,Z3570,(R Z4892 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4939 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R u61 Z6031 61),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z7327,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3653⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5108 u29 29) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1113 94),Z6766,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2253,Z7551,Z2253,Z2253⟩,(R Z4058 u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z5271 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1430,Z6920,Z1430,Z1430⟩,⟨Z2646,(R Z7823 u108 108),Z2646,Z2646⟩,(R Z4376 u29 29)⟩,⟨⟨Z647,(R Z5511 u29 29),Z647,Z647⟩,⟨Z1749,Z7102,Z1749,Z1749⟩,Z3382,(R Z4778 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4972 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R u61 Z6431 61),Z885,Z885⟩,⟨(R u71 Z2023 71),Z7385,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3780⟩,⟨⟨(R u7 Z304 7),(R Z5141 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z6802 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7592 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4139 u84 84)⟩,⟨⟨Z479,(R (R Z5321 u90 90) u114 114),Z479,Z479⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6966,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R (R Z2766 u118 118) u125 125),Z4463⟩,⟨⟨(R u94 Z690 94),(R Z5544 u29 29),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1819,(R Z7167 u108 108),Z1819,Z1819⟩,Z3454,(R Z4813 u29 29)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5036 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z6715,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2081 u120 120),(R (R Z7449 u28 28) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3859⟩,⟨⟨(R u71 Z329 71),(R (R Z5194 u29 29) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z6837 u52 52),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2454,(R Z7692 u28 28),Z2454,Z2454⟩,(R Z4191 u90 90)⟩,⟨⟨(R u107 Z538 107),(R Z5353 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7038,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z4644 u45 45)⟩,⟨⟨(R u71 Z742 71),(R Z5632 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1856,Z7222,Z1856,Z1856⟩,Z3517,Z4861⟩⟩,⟨⟨⟨Z162,(R Z5071 u84 84),Z162,Z162⟩,⟨Z1070,(R Z6738 u28 28),Z1070,Z1070⟩,⟨(R (R Z2162 u46 46) u58 58),Z7501,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R Z3988 u90 90)⟩,⟨⟨(R u71 Z361 71),(R (R Z5227 u29 29) u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z6869,Z1358,Z1358⟩,⟨(R u121 Z2548 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4284 u45 45) u90 90)⟩,⟨⟨Z577,(R (R (R Z5393 u45 45) u53 53) u90 90),Z577,Z577⟩,⟨(R u65 Z1695 65),(R Z7072 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z4749⟩,⟨⟨Z794,(R Z5766 u45 45),Z794,Z794⟩,⟨Z1924,Z7278,Z1924,Z1924⟩,Z3611,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4944 u45 45) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R u61 Z6139 61),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z7336,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3708⟩,⟨⟨Z267,(R Z5117 u84 84),Z267,Z267⟩,⟨(R Z1125 u118 118),Z6780,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2257,Z7560,Z2257,Z2257⟩,Z4094⟩,⟨⟨(R u65 Z428 65),(R Z5285 u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1443 u90 90),Z6927,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2655,(R Z7843 u108 108),Z2655,Z2655⟩,(R (R Z4406 u29 29) u53 53)⟩,⟨⟨Z653,(R Z5519 u29 29),Z653,Z653⟩,⟨Z1760,Z7123,Z1760,Z1760⟩,Z3413,(R (R Z4785 u29 29) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4989,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R u61 Z6503 61),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u56 Z2044 56),Z7406,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3786⟩,⟨⟨(R u7 Z309 7),(R (R Z5151 u84 84) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z6811,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u127 Z2430 127),Z7613,(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R Z4151 u84 84)⟩,⟨⟨(R Z489 u90 90),(R (R Z5330 u29 29) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u127 Z1583 127),Z6985,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2825,Z4486⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5560 u29 29) u45 45) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,Z7181,Z1825,Z1825⟩,Z3471,(R (R Z4818 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5045 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R Z6721 u28 28),Z973,Z973⟩,⟨(R u121 Z2117 121),(R Z7470 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3863⟩,⟨⟨(R u71 Z333 71),(R Z5198 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6843 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2472,(R Z7708 u108 108),Z2472,Z2472⟩,Z4227⟩,⟨⟨Z548,(R Z5363 u90 90),Z548,Z548⟩,⟨Z1637,(R Z7043 u28 28),Z1637,Z1637⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4655⟩,⟨⟨(R u71 Z749 71),Z5665,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1866 u108 108),Z7241,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3528,Z4866⟩⟩,⟨⟨⟨Z166,(R (R Z5077 u84 84) u90 90),Z166,Z166⟩,⟨Z1076,Z6743,Z1076,Z1076⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7512 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z4002⟩,⟨⟨(R u71 Z365 71),Z5237,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,(R Z6878 u108 108),Z1369,Z1369⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4294 u90 90)⟩,⟨⟨Z586,(R (R Z5399 u53 53) u90 90),Z586,Z586⟩,⟨(R u65 Z1703 65),(R Z7078 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3322,(R Z4755 u84 84)⟩,⟨⟨Z803,(R (R Z5775 u53 53) u114 114),Z803,Z803⟩,⟨Z1937,Z7293,Z1937,Z1937⟩,Z3616,(R (R Z4915 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4948 u53 53) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,(R u61 Z6247 61),Z875,Z875⟩,⟨(R u71 Z2010 71),Z7340,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3756⟩,⟨⟨Z288,(R Z5125 u84 84),Z288,Z288⟩,⟨(R u7 Z1137 7),Z6788,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2261,(R Z7578 u28 28),Z2261,Z2261⟩,(R Z4124 u84 84)⟩,⟨⟨Z440,(R Z5292 u114 114),Z440,Z440⟩,⟨(R u94 Z1476 94),Z6933,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R Z2713 u114 114) u120 120),(R Z4438 u45 45)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5525 u29 29),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,Z7147,Z1765,Z1765⟩,Z3427,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4996 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R u61 (R Z6527 u52 52) 61),Z926,Z926⟩,⟨Z2058,Z7416,Z2058,Z2058⟩,Z3826⟩,⟨⟨(R u71 Z319 71),(R (R Z5167 u45 45) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z6816 u52 52),Z1182,Z1182⟩,⟨(R u127 Z2435 127),(R Z7627 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R Z4163 u84 84)⟩,⟨⟨Z493,(R (R (R Z5336 u29 29) u53 53) u90 90),Z493,Z493⟩,⟨(R u127 Z1592 127),Z7002,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 Z2866 127),Z4562⟩,⟨⟨(R u7 Z716 7),(R (R Z5575 u29 29) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,(R Z7200 u52 52),Z1833,Z1833⟩,Z3491,(R Z4830 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z6727 u108 108),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7484 u52 52) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3875⟩,⟨⟨(R u7 Z337 7),(R Z5203 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z6856,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7723 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z4247⟩,⟨⟨Z555,(R (R Z5374 u45 45) u90 90),Z555,Z555⟩,⟨(R u94 Z1646 94),Z7055,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z4734⟩,⟨⟨Z771,(R (R Z5683 u45 45) u53 53),Z771,Z771⟩,⟨Z1871,(R Z7250 u28 28),Z1871,Z1871⟩,Z3564,(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1088,Z6751,Z1088,Z1088⟩,⟨(R u107 Z2228 107),Z7517,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z4022⟩,⟨⟨(R u71 Z369 71),Z5245,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1375,Z6894,Z1375,Z1375⟩,⟨Z2613,(R (R Z7792 u52 52) u108 108),Z2613,Z2613⟩,(R (R Z4299 u53 53) u90 90)⟩,⟨⟨(R Z596 u108 108),(R (R Z5406 u90 90) u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1724,Z7086,Z1724,Z1724⟩,Z3351,(R Z4768 u90 90)⟩,⟨⟨Z807,(R (R (R Z5824 u45 45) u53 53) u114 114),Z807,Z807⟩,⟨Z1957,Z7300,Z1957,Z1957⟩,Z3620,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4933 u53 53),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R u61 Z5959 61),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7314,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3645⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5104 u29 29) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6760 u108 108),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z7534,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u1 Z398 1),Z5258,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u123 123),Z6912,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2642,(R Z7810 u52 52),Z2642,Z2642⟩,Z4342⟩,⟨⟨(R Z621 u45 45),(R Z5446 u45 45),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1736,Z7096,Z1736,Z1736⟩,Z3372,Z4774⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4968 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z880,(R u61 (R Z6395 u52 52) 61),Z880,Z880⟩,⟨(R u71 Z2019 71),Z7378,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3775⟩,⟨⟨Z297,(R (R Z5134 u53 53) u84 84),Z297,Z297⟩,⟨(R u7 Z1149 7),(R Z6796 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7584 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z4134 u29 29) u84 84)⟩,⟨⟨Z462,(R Z5314 u90 90),Z462,Z462⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6952,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2758,(R Z4447 u114 114)⟩,⟨⟨(R u94 Z681 94),(R Z5532 u29 29),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u107 Z1808 107),(R Z7163 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3446,(R (R Z4795 u53 53) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5019,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R u61 (R Z6695 u52 52) 61) u108 108),Z943,Z943⟩,⟨(R Z2077 u120 120),(R Z7442 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3831⟩,⟨⟨(R u71 Z326 71),(R (R Z5181 u84 84) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1199,Z6832,Z1199,Z1199⟩,⟨(R u127 Z2443 127),(R (R Z7683 u52 52) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z4182 u84 84)⟩,⟨⟨(R Z519 u43 43),(R (R Z5346 u90 90) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1614,(R Z7031 u108 108),Z1614,Z1614⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4631 u45 45)⟩,⟨⟨(R u71 Z736 71),(R Z5625 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1847,(R Z7211 u108 108),Z1847,Z1847⟩,Z3509,(R Z4843 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,Z6735,Z1053,Z1053⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z7496,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,(R Z3978 u84 84)⟩,⟨⟨(R u7 Z342 7),(R Z5216 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z6864,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z7744 u28 28) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,(R Z4266 u90 90)⟩,⟨⟨Z573,(R Z5380 u90 90),Z573,Z573⟩,⟨(R u65 Z1689 65),(R Z7064 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 Z3257 127),(R Z4743 u45 45)⟩,⟨⟨Z780,(R Z5711 u114 114),Z780,Z780⟩,⟨Z1920,Z7273,Z1920,Z1920⟩,Z3572,(R Z4899 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4940 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R u61 Z6055 61),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z7332,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3672⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5109 u29 29) u84 84) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z6767,Z1114,Z1114⟩,⟨Z2254,(R Z7557 u108 108),Z2254,Z2254⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z422 65),Z5272,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,Z6924,Z1439,Z1439⟩,⟨Z2649,(R Z7825 u52 52),Z2649,Z2649⟩,(R (R Z4392 u29 29) u45 45)⟩,⟨⟨Z649,(R (R Z5513 u29 29) u45 45),Z649,Z649⟩,⟨Z1753,(R Z7103 u108 108),Z1753,Z1753⟩,Z3384,Z4779⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4973 u29 29) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R (R u61 Z6435 61) u108 108),Z887,Z887⟩,⟨Z2030,(R (R Z7393 u52 52) u108 108),Z2030,Z2030⟩,Z3782⟩,⟨⟨(R u7 Z305 7),(R (R Z5142 u84 84) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z6804 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2347 u125 125),(R (R Z7593 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4142 u84 84)⟩,⟨⟨Z481,(R (R Z5327 u29 29) u90 90),Z481,Z481⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6976,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2767 u118 118) u125 125),Z4474⟩,⟨⟨(R u94 Z692 94),(R (R Z5545 u29 29) u114 114),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1820,(R (R Z7168 u52 52) u108 108),Z1820,Z1820⟩,Z3455,(R Z4814 u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z6716,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2082 u120 120),Z7456,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3860⟩,⟨⟨(R u71 Z330 71),(R Z5195 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6838,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2459,(R Z7696 u28 28),Z2459,Z2459⟩,Z4203⟩,⟨⟨Z540,(R (R Z5355 u45 45) u90 90),Z540,Z540⟩,⟨(R (R Z1631 u28 28) u64 64),Z7039,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2961 121),(R Z4650 u114 114)⟩,⟨⟨(R u71 Z745 71),Z5636,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1857,(R Z7223 u108 108),Z1857,Z1857⟩,Z3519,(R Z4862 u114 114)⟩⟩,⟨⟨⟨Z163,(R (R Z5073 u84 84) u90 90),Z163,Z163⟩,⟨Z1072,Z6739,Z1072,Z1072⟩,⟨Z2171,Z7503,Z2171,Z2171⟩,Z3990⟩,⟨⟨(R u71 Z362 71),(R (R Z5229 u29 29) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z6870 u108 108),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2550 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4286 u90 90)⟩,⟨⟨Z578,(R (R Z5395 u45 45) u90 90),Z578,Z578⟩,⟨(R u65 Z1698 65),Z7074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4751 u84 84)⟩,⟨⟨Z797,(R Z5768 u114 114),Z797,Z797⟩,⟨Z1925,(R Z7283 u108 108),Z1925,Z1925⟩,Z3613,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4945 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R u61 Z6151 61),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),Z7337,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3713⟩,⟨⟨Z268,(R (R Z5119 u45 45) u84 84),Z268,Z268⟩,⟨Z1129,Z6782,Z1129,Z1129⟩,⟨Z2258,(R Z7561 u108 108),Z2258,Z2258⟩,Z4103⟩,⟨⟨(R u65 Z430 65),(R (R Z5286 u45 45) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6928 u108 108),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2658,(R (R Z7844 u52 52) u108 108),Z2658,Z2658⟩,(R Z4414 u29 29)⟩,⟨⟨Z654,(R Z5521 u29 29),Z654,Z654⟩,⟨(R Z1761 u114 114),(R Z7124 u108 108),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z3422,(R Z4786 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4991,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u61 Z6507 61),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u56 Z2047 56),(R Z7407 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3787⟩,⟨⟨(R u7 Z310 7),(R (R Z5153 u53 53) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),Z6813,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2432 107),(R Z7614 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R Z4152 u84 84)⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5332 u29 29) u45 45) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u127 Z1586 127),(R Z6990 u52 52),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u56 Z2831 56),(R Z4490 u114 114)⟩,⟨⟨(R u7 Z710 7),(R (R Z5564 u29 29) u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,(R Z7192 u28 28),Z1827,Z1827⟩,Z3472,(R (R Z4820 u29 29) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5057 u84 84) u90 90),Z88,Z88⟩,⟨Z976,Z6723,Z976,Z976⟩,⟨(R u121 Z2119 121),Z7474,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3864⟩,⟨⟨Z334,(R (R Z5200 u45 45) u90 90),Z334,Z334⟩,⟨(R u121 Z1274 121),(R (R Z6844 u28 28) u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7713,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4228⟩,⟨⟨Z550,(R (R Z5365 u45 45) u90 90),Z550,Z550⟩,⟨Z1638,Z7046,Z1638,Z1638⟩,Z3071,Z4666⟩,⟨⟨(R u71 Z751 71),(R Z5666 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1867,Z7243,Z1867,Z1867⟩,Z3530,(R Z4876 u45 45)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5078 u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1077,(R Z6744 u108 108),Z1077,Z1077⟩,⟨(R (R Z2187 u110 110) u122 122),Z7513,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z4006⟩,⟨⟨(R u71 Z366 71),(R Z5239 u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R (R Z6879 u52 52) u108 108),Z1370,Z1370⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z7777,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4295 u90 90)⟩,⟨⟨Z589,(R Z5401 u90 90),Z589,Z589⟩,⟨(R u65 Z1704 65),Z7082,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3326,(R Z4758 u84 84)⟩,⟨⟨Z804,(R Z5777 u114 114),Z804,Z804⟩,⟨(R (R Z1945 u46 46) u54 54),Z7294,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3617,(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4950 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,(R u61 Z6307 61),Z876,Z876⟩,⟨(R u71 Z2012 71),Z7346,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3759⟩,⟨⟨Z293,(R Z5127 u84 84),Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z6789 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,Z7579,Z2262,Z2262⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z452,(R Z5294 u53 53),Z452,Z452⟩,⟨(R u94 Z1481 94),Z6938,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4440 u45 45)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5526 u29 29) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1787 u43 43),(R Z7148 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3428,(R (R Z4791 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5006 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R u61 (R Z6551 u28 28) 61),Z928,Z928⟩,⟨Z2061,Z7418,Z2061,Z2061⟩,Z3827⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5168 u45 45) u53 53) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1187,(R Z6825 u108 108),Z1187,Z1187⟩,⟨(R u127 Z2437 127),(R (R Z7628 u52 52) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R (R Z4166 u84 84) u114 114)⟩,⟨⟨Z514,(R (R Z5338 u29 29) u90 90),Z514,Z514⟩,⟨(R u127 Z1597 127),Z7016,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2868 127),(R Z4566 u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z5590 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z7202,Z1836,Z1836⟩,Z3498,(R Z4832 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5061 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z6731,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2128 121),(R Z7488 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3881⟩,⟨⟨(R u7 Z338 7),(R Z5206 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z6857,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2489,Z7724,Z2489,Z2489⟩,(R Z4254 u90 90)⟩,⟨⟨Z557,(R Z5375 u90 90),Z557,Z557⟩,⟨Z1649,Z7056,Z1649,Z1649⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4735 u90 90)⟩,⟨⟨Z774,(R Z5685 u45 45),Z774,Z774⟩,⟨Z1899,(R Z7252 u28 28),Z1899,Z1899⟩,Z3566,(R Z4885 u53 53)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5086 u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1097 u30 30),Z6753,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 Z2230 107),(R Z7518 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z4026 u114 114)⟩,⟨⟨(R u71 Z370 71),Z5248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R Z6897 u108 108),Z1379,Z1379⟩,⟨Z2632,Z7798,Z2632,Z2632⟩,(R (R Z4300 u53 53) u90 90)⟩,⟨⟨(R Z597 u108 108),(R (R Z5408 u53 53) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1726,Z7087,Z1726,Z1726⟩,Z3352,Z4769⟩,⟨⟨Z808,(R (R Z5826 u45 45) u114 114),Z808,Z808⟩,⟨Z1963,Z7301,Z1963,Z1963⟩,Z3632,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18490 ok18490)
