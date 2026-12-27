import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31580 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 15435874344) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 792714906532446228) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040878283) (lf 7969741119849947774998) (lf 16040878283) (lf 16040878283))) (node (node (lf 112710479126669) (lf 100064618610742) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 101165807435784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 6494001599448057430048) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1035953265466703936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006204616) (lf 5682263784414951669772) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178765) (lf 972868785957175334) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682651) (lf 1080949679992864796) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926681079912863791333380) (lf 14227783764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 8191264172823892541452) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 108858631127110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1080958476085624876) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 972885279906660420) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 1071957876451164182) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590002182) (lf 116557292929088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 900822184887844922) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762974726248130400632852) (lf 1071947978161569800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 972878685319921696) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 10469310492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 9150539933640156676168) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245001371) (lf 6272568601973985820684) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 96764003221552) (lf 3522841) (lf 3522841))) (node (node (lf 6375612447) (lf 100062001020968) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 125351037239382) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 7969687075554907602964) (lf 15369789637) (lf 15369789637)) (node (lf 3178833) (lf 1071978764487688286) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 9060401192) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 954857685445673004) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 747678904554258440) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 6272613645666841002010) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 13422911560) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 122058139484168) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315055288) (lf 8191327234213792120864) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738724379) (lf 8412553052910864777244) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 126457259802696) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 7010483400919983849484) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 972886383511928902) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 918844280247222312) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 126458467762266) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 855785094202769428) (lf 135805189808295) (lf 135805189808295)) (lf 3473755))) (node (node (node (lf 106507) (lf 918828887084204043) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 855766396733407240) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107185) (lf 765696606027989018) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 1106006) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 13690830912) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 972886377069330440) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018097) (lf 101166210482214) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618172539944263818) (lf 900805693824106524) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13356277955) (lf 1035940071327137868) (lf 13356277955) (lf 13356277955)) (node (lf 122610177917086) (lf 765688909446594572) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 891817186803892286) (lf 3522871) (lf 3522871))) (node (node (lf 6644097059) (lf 1026937269984591912) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 131956831289446) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273269289) (lf 972858890352525332) (lf 57731273269289) (lf 57731273269289)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 7527091331768779194412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14497161412) (lf 792721503199559712) (lf 14497161412) (lf 14497161412)) (node (lf 130857723248842) (lf 828759098526138390) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112711552835717) (lf 1035927979182309430) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 12214517814) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 972865486348091400) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 747685506053357600) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 15436177510) (lf 14295474325) (lf 14295474325)) (node (lf 34638576115755) (lf 1117024657037197376) (lf 34638576115755) (lf 34638576115755)) (node (lf 16644776136) (lf 6493920523659648335884) (lf 16644776136) (lf 16644776136)) (node (lf 3293453) (lf 972870984980430890) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 1080980466318442580) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 972854492306014220) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 999907975907491910) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 900805696441352220) (lf 1597579) (lf 1597579)) (node (lf 1333122667527872550) (lf 7822320301741961707564) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 59928820162635) (lf 666609712007053320) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175177957) (lf 855766399552307222) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 1105984) (lf 1433745) (lf 1433745)) (node (lf 131953275027628) (lf 1116994970222854202) (lf 131953275027628) (lf 131953275027628)) (node (lf 119311307530437) (lf 855780690384781320) (lf 119311307530437) (lf 119311307530437)) (node (lf 136356019617974) (lf 7231979448788838760480) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 2214780937) (lf 8412490002516081475612) (lf 2214780937) (lf 2214780937)) (node (lf 4094124061) (lf 13422477384) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253801626) (lf 675616915288408076) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 891817192172601406) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 900822184887795752) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 786518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 7010483405318030360596) (lf 61029942616135) (lf 61029942616135)) (lf 3342673))) (node (node (node (lf 73735) (lf 125353654517800) (lf 73735) (lf 73735)) (node (lf 11068316686594672508940) (lf 11543429164) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 990904631520952460) (lf 891794094777597960) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 6272640667264605274138) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 13690830855) (lf 5435957261) (lf 5435957261)) (node (lf 1515699) (lf 954873077803057216) (lf 1515699) (lf 1515699)) (node (lf 65427317907527) (lf 891817184522125320) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007675) (lf 828755801064947750) (lf 1007675) (lf 1007675))) (node (node (lf 87421711769747) (lf 918820090991345692) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015575691422) (lf 954875276960628812) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853149) (lf 6272640659568023879692) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 972888582535184458) (lf 3522857) (lf 3522857))) (node (node (lf 53330676293661) (lf 1026930672914726952) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035937878814244998) (lf 15301640288) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108012517094375590) (lf 7231979442191768993812) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277151))) (node (node (node (lf 1155211) (lf 94567328907308) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1026920777310011446) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 972859988789870600) (lf 13893198023) (lf 13893198023)) (node (lf 132507124990128) (lf 855785094605422618) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403094675) (lf 14630469639) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 1080980466318344256) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901719) (lf 111056043720712) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 918820092333621276) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 122610177917086) (lf 855785093665898508) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473723) (lf 8191327250706466537534) (lf 3473723) (lf 3473723))) (node (node (lf 1859747) (lf 136347495612456) (lf 1859747) (lf 1859747)) (node (lf 44535120437257) (lf 666609718919331852) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 7969687076654419230742) (lf 66527500738633) (lf 66527500738633)) (lf 3211631)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 8412553061706957799468) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175256455500821782538) (lf 101166210834470) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857051963562) (lf 792716004769005590) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7527046280383705464964) (lf 12214951990) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 12214599734) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 792724797103849480) (lf 14295916739) (lf 14295916739)) (node (lf 135255098540210) (lf 7010555469509138186272) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3691241495) (lf 16643981319) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550665754) (lf 918844281589432392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 7305577262904345001996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 999900284157935664) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489084564) (lf 954857684640038952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747322053) (lf 125358553464916) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 8191327257303536304202) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 8855337969871575646252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710733) (lf 101164465094664) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 891795194960723990) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 109960223178824) (lf 1695883) (lf 1695883)) (node (lf 131953275011216) (lf 918836584336949306) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311307415701) (lf 972874282441244680) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 855771897110446112) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972959253) (lf 819740898383806492) (lf 5972959253) (lf 5972959253)) (node (lf 1564735) (lf 1117002666804510792) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 6272586616372495335436) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 999903583229689918) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 12482723880) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 15435874390) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 6494001592850987663380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473749))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410572) (lf 1116987273641721900) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1062970472097415308) (lf 999880487445102600) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913457) (lf 7453232287984164061210) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 14227767307) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1117002666804314176) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 999903577189629960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 893021) (lf 828759099599880230) (lf 893021) (lf 893021))) (node (node (lf 120407060603027) (lf 85768349941788) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047702560) (lf 8855392030659290234956) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 995415378645057692) (lf 7453232280287582666764) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3391789) (lf 1071975470918910040) (lf 3391789) (lf 3391789))) (node (node (lf 88521290514576) (lf 13422362664) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453701) (lf 16643981408) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 7453367392674450538516) (lf 66527500755045) (lf 66527500755045)) (lf 3408225))) (node (node (node (lf 1155085) (lf 11543085067) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 900819986804178998) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 855768595756695560) (lf 16040714439) (lf 16040714439)) (node (lf 1007735) (lf 7453340374375221149722) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 125353654517856) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 704576) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 118753162035208) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 8191210143922015158310) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 126457528238156) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 7453340366678639755276) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 891820485338775620) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 136347495694376) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 747674512212148236) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642281) (lf 828750302432985110) (lf 66528037642281) (lf 66528037642281)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 918828887084367916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 96765278289968) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194605) (lf 101165136740374) (lf 7584194605) (lf 7584194605))) (node (node (lf 385035) (lf 12482723851) (lf 385035) (lf 385035)) (node (lf 35737416572945) (lf 8855473083357955145782) (lf 35737416572945) (lf 35737416572945)) (node (lf 981901281160872082) (lf 91264834125832) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023543) (lf 792721502327144480) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 85766202261532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816351084699) (lf 954873077937373256) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 8191020978444014092300) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 7969849220534656024624) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 9150666041026793046100) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418583777378) (lf 7453160227091591118868) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3342667) (lf 1071975465952673872) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 9060220968) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 8412634126500250615852) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947140) (lf 999876089398525960) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648379043718479918) (lf 82470352060438) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1433759) (lf 1035937874786959432) (lf 1433759) (lf 1433759)) (node (lf 1532083) (lf 12482953274) (lf 1532083) (lf 1532083)) (node (lf 972894631594852500) (lf 107764488110088) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775325369) (lf 7969903254934091546656) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056275651919880) (lf 100066027552796) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 96111964126363120197550110) (lf 9150611991234194735176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 7969687071156861091852) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 107764488208452) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 125351036977192) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1026940568519573594) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 7010555462912068419604) (lf 127008828350631) (lf 127008828350631)) (lf 3424599))) (node (node (node (lf 4899020805) (lf 1138728) (lf 4899020805) (lf 4899020805)) (node (lf 15906218155) (lf 125355869110316) (lf 15906218155) (lf 15906218155)) (node (lf 6376005711) (lf 747680004065902600) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 7010528444612839030810) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 125353386082390) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 112156629106752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 107757508788232) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 855785095410728998) (lf 2105581) (lf 2105581))) (node (node (lf 120409073901723) (lf 1116978477548437532) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 981896875395989580) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 828755799320117260) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178801) (lf 8191237178713918963774) (lf 3178801) (lf 3178801))) (node (node (lf 10805805200) (lf 1026932871938015272) (lf 10805805200) (lf 10805805200)) (node (lf 48933703852103) (lf 9150666049822886068324) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243913) (lf 909808493958610964) (lf 62129454243913) (lf 62129454243913)) (lf 3375461))) (node (node (node (lf 81000834017446539126980612) (lf 900819990092513334) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 918834385984782390) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 999883785980035080) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007715) (lf 84669375315994) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 1080989264223535204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 126450683084864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 118754235842568) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 7969903258232626429990) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 9150566931048665137180) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55530505183301) (lf 116554675699796) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 891789699013197836) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440961) (lf 909835981749305414) (lf 3440961) (lf 3440961))) (node (node (lf 1417349) (lf 1117018059967332392) (lf 1417349) (lf 1417349)) (node (lf 99135754527523827993837576) (lf 972854493581082636) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040960227) (lf 720658410730946582) (lf 16040960227) (lf 16040960227)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 1117024657037197352) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490503876) (lf 747680009770287126) (lf 13490503876) (lf 13490503876)) (node (lf 16040878251) (lf 8191102048734865047574) (lf 16040878251) (lf 16040878251))) (node (node (lf 112711552868493) (lf 100062001020939) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 100062001283126) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 855771894291628040) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 828753601639006240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408787) (lf 1080990363735162982) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 1080989262411497536) (lf 16711622839) (lf 16711622839)) (node (lf 14564360392) (lf 5903624713299868942348) (lf 14564360392) (lf 14564360392)) (node (lf 3195149) (lf 999890383721447462) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 1116978477548699676) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 119860995244116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 909804097522712588) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 1071965570347958342) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 85771235426332) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 1116987273641459756) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 108859906195526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941733) (lf 7305766419586253045782) (lf 1941733) (lf 1941733))) (node (node (lf 1187979) (lf 9060401216) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 918836583665762362) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974708232082422267924) (lf 891806189405683720) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130791) (lf 999900283084193824) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214780949) (lf 7379472334386467536924) (lf 2214780949) (lf 2214780949)) (node (lf 855786745484361882) (lf 116561655005256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 828744804203675660) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 972874283515314224) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 126450683084886) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 6125039689778361270292) (lf 15906676933) (lf 15906676933)) (lf 3211601))) (node (node (node (lf 1220741) (lf 9060483112) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 8855392013067104190508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 792714901499052040) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 7010483408616565243930) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 981896874993221643) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 12348882952) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708208312) (lf 972865487422292000) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 50031738740763) (lf 9150422815860589019164) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844192430) (lf 9150666034429723279432) (lf 105015844192430) (lf 105015844192430)) (node (lf 6241755165) (lf 7453205258689818394636) (lf 6241755165) (lf 6241755165)) (node (lf 3375401) (lf 999907981276201030) (lf 3375401) (lf 3375401))) (node (node (lf 1318945) (lf 954873077803057192) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 131956025983066) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846534) (lf 101165002522644) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139))) (node (node (node (lf 221195) (lf 954857684640038923) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 891795194289242120) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 8781415875692177211418) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812111379) (lf 704523) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 116554004594752) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 999907975236206600) (lf 6510288983) (lf 6510288983)) (node (lf 17249009904) (lf 972878685722574886) (lf 17249009904) (lf 17249009904))) (node (node (lf 8043618171440365453450) (lf 9150485866255372320796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624713411) (lf 1117004865827766348) (lf 13624713411) (lf 13624713411)) (node (lf 14967062686) (lf 792710505600253964) (lf 14967062686) (lf 14967062686)) (node (lf 3359035) (lf 8191264200311683235902) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 1035944469373550632) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 136354877866086) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 6125012669280108625942) (lf 66528037642341) (lf 66528037642341)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3506553) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 819749696624312364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 792721503602212896) (lf 1663051) (lf 1663051)) (node (lf 130857723248810) (lf 7010555464011580047382) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112711552966797) (lf 1080963973643681803) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8412697182392592056374) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 999887084514967560) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 7010528447911373914144) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 1117024658312331376) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115739) (lf 16107044928) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354006204616) (lf 828743704692031500) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326221) (lf 855785096081817648) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 131951865233436) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 1117009263874277460) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 8781623033578455236620) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 8781650087062056714310) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 85770967367708) (lf 1335443) (lf 1335443)) (node (lf 1333122667058085896) (lf 900814489917128748) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 44535388921869) (lf 675616911396012040) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 7453367393773962166294) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 524299) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 12482773050) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307530389) (lf 891809487940616200) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 855771895499833376) (lf 2039929) (lf 2039929))) (node (node (lf 5972959255) (lf 8855211860285916020764) (lf 5972959255) (lf 5972959255)) (node (lf 4362575917) (lf 119860189937736) (lf 4362575917) (lf 4362575917)) (node (lf 990912328639266970) (lf 8191029985643268849676) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326235) (lf 909831590682116158) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 918836583665713192) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 1117018059967332438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 7453205263087864905748) (lf 61029942616103) (lf 61029942616103)) (lf 3375445))) (node (node (node (lf 188423) (lf 126453166161960) (lf 188423) (lf 188423)) (node (lf 11068532865974057410602) (lf 119858310889516) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1062962225558880396) (lf 909808493555515400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317645164718) (lf 828753601236353050) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731785) (lf 13690830859) (lf 2214731785) (lf 2214731785)) (node (lf 1466517) (lf 109956934729792) (lf 1466517) (lf 1466517)) (node (lf 52232641372183) (lf 909831583300042760) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007725) (lf 7010528451209908797478) (lf 1007725) (lf 1007725))) (node (node (lf 102815008792731) (lf 954848888547180572) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 954875277631717452) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 6494001588452941152268) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 12348883024) (lf 3195179) (lf 3195179))) (node (node (lf 4362346513) (lf 1035937872303685672) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177416278150) (lf 15435874400) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720617126) (lf 7969849205141493235732) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163))) (node (node (node (lf 1269899) (lf 1080958476085460999) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1080963973643763766) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 999881586956746760) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 909828290133966874) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013707411) (lf 14630838362) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1117009263874179136) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 972888576092618760) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 8412634117704157593628) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 909828289194442764) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 972881980096708670) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 704552) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 675616918174089228) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 8191048005539336503318) (lf 66527500738601) (lf 66527500738601)) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 9150422824656682041388) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 101166881873968) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 855785094336987158) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 102263910039610) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 8486529194683838267446) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 101166210138120) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 792721500716531744) (lf 991349) (lf 991349))) (node (node (lf 5838725143) (lf 16644104312) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550600218) (lf 8412634141893413404744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 7453151215494289850380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 101166881767472) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489084556) (lf 94563771711528) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840344261) (lf 8855473099850629562452) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162520133) (lf 6493929535256949604372) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162443) (lf 972888577166475338) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 100064886702120) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 109962706092076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132727140421) (lf 882782497342062600) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 891795196571336726) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 981894678989979720) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 8486421110491804434490) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 999895880608120840) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988130267224) (lf 7969876233336327274528) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5972860937) (lf 7527091322972686172188) (lf 5972860937) (lf 5972860937)) (node (lf 35738356244535) (lf 13422559304) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 828747003226963980) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 104465953521726) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 109955995140136) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 1117024657037197398) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 828753600833699860) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490133))) (node (node (node (lf 1368199) (lf 327687) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 11543511084) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 81370839941128) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 8191102050933888303130) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 119856096297046) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 13422362688) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 104460584468488) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 892989) (lf 7010555472807673069606) (lf 892989) (lf 892989))) (node (node (lf 120409073885339) (lf 1026906483658850332) (lf 120409073885339) (lf 120409073885339)) (node (lf 11806208975238779502624) (lf 116561923440716) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1826911) (lf 8191102043237306908684) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 122058139566174) (lf 3440941) (lf 3440941))) (node (node (lf 88521290514576) (lf 954875276826345512) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166964805) (lf 8855473108646722584676) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 882786896194338836) (lf 57731273498697) (lf 57731273498697)) (lf 3440993))) (node (node (node (lf 42334217805837) (lf 11543863340) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 891797393312530440) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 8191210137324945391642) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 1106016) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 119853210615872) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385289) (lf 122052099571720) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 855775195645329446) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521677) (lf 10469687324) (lf 51129505521677) (lf 51129505521677)) (node (lf 8338874188302428700867) (lf 9150666036628746534988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517712) (lf 8191237151226128269324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 972885277557784644) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 786472) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 855760903269236748) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 7010483406417541988374) (lf 62129453998121) (lf 62129453998121)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 954857684640202796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 972874284790382640) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 972878684648833046) (lf 7315693645) (lf 7315693645))) (node (node (lf 647179) (lf 12483387450) (lf 647179) (lf 647179)) (node (lf 62126769446953) (lf 126456051843126) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 972868784883023880) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 8781442900588476366880) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871553228934) (lf 900805692213231644) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155454634) (lf 954873078608461896) (lf 104466155454634) (lf 104466155454634)) (node (lf 121510733373595) (lf 666609717644263436) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 855780693203468336) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 11543085096) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 131955623329876) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604255219359170628) (lf 7969669061156398088212) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391821) (lf 122052770775120) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 9328656424) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 8855355984270085161004) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 76972793364488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143398363182) (lf 8191327228716233981974) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 119859250413626) (lf 1466531) (lf 1466531)) (node (lf 990909030104334484) (lf 108863999754248) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956054201) (lf 8191264183819008819232) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1261056276323024904) (lf 7379535384781250838556) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 11732412989545260630046) (lf 125357748158536) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 8191048000041778364428) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 972885284000301124) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 126450682822696) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1117012562409160794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 7969786154746709934100) (lf 135805726941383) (lf 135805726941383)) (lf 3359067))) (node (node (node (lf 4899282953) (lf 837764092583575563) (lf 4899282953) (lf 4899282953)) (node (lf 11879686285) (lf 126455380754476) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 765694402843820040) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510992464) (lf 765696604417376282) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587985) (lf 126452897726550) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 1035940071326974016) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 972885277557686280) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105565) (lf 882806693175001126) (lf 2105565) (lf 2105565))) (node (node (lf 120409073868947) (lf 10469507100) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8412697194487219961932) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 7305676342096147333132) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 891817185193279550) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 13690830888) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 131956697071716) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243881) (lf 972858889278717972) (lf 62129454243881) (lf 62129454243881)) (lf 3391845))) (node (node (node (lf 81000834017453136398098442) (lf 954863185621057590) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 8412634131997808754742) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 84669374873608) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007699) (lf 1071941381092147226) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 1117018060974129252) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 131948912312384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 122052770775048) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 999890383050244134) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 119857237147676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55531042054213) (lf 1026937269984608340) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 8781541968785162420236) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 8191264204709729747014) (lf 3473729) (lf 3473729))) (node (node (lf 1876141) (lf 15301640232) (lf 1876141) (lf 1876141)) (node (lf 99135754527527676485861384) (lf 999876090942701580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960203) (lf 6494001593950499291158) (lf 16040960203) (lf 16040960203)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 16107044904) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746303684) (lf 792716006044074006) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040681643) (lf 747680008495218710) (lf 16040681643) (lf 16040681643))) (node (node (lf 95118293049477) (lf 1026920779927552054) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1026920777310191670) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 891800691847462920) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7969741125347505913888) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 1117019160754192486) (lf 10537312389) (lf 10537312389)) (node (lf 16644513974) (lf 15301640256) (lf 16644513974) (lf 16644513974)) (node (lf 16644776148) (lf 6124985642184786214924) (lf 16644776148) (lf 16644776148)) (node (lf 3244301) (lf 8781650069469870669862) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 10469769244) (lf 121506572230805) (lf 121506572230805)) (node (lf 112713432342723) (lf 1026937269984690260) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 8781559983183671934988) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 8191327255104513048646) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 774704900767711243) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 11543248940) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 118755510911056) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 7969849206241004863510) (lf 1941709) (lf 1941709))) (node (node (lf 1187975) (lf 119856096297024) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 954865381221597242) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 999892582073188360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 101165808025632) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675913) (lf 7527046286976412385308) (lf 1543675913) (lf 1543675913)) (node (lf 4362575931) (lf 109957605933128) (lf 4362575931) (lf 4362575931)) (node (lf 999920078253867210) (lf 7231799293808627335180) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 999895881279586352) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 1035927976698888232) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 131948912312406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 129757741859012) (lf 6493974571253223391252) (lf 129757741859012) (lf 129757741859012)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 6442778635) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 101165002031112) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 7453205266386399789082) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 981896878281670732) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 130854232637448) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754200232120) (lf 999887085186564128) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 85231410240267290920763402) (lf 102265050841116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192414) (lf 131954818023496) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832853205) (lf 7969714092754625363980) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 108864000032838) (lf 3408169) (lf 3408169))) (node (node (lf 4362346525) (lf 109956934729768) (lf 4362346525) (lf 4362346525)) (node (lf 927851487757353094) (lf 136354072559706) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108016365720846502) (lf 999900282278887444) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539291))) (node (node (node (lf 352267) (lf 981879282806915083) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 900819985864589366) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 909809593067159560) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541484) (lf 792718202181648410) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812127763) (lf 1138774) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 116554675683392) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 108858631045128) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539877081226) (lf 109961632350236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 13690994764) (lf 14161584323) (lf 14161584323)) (node (lf 122610177917086) (lf 792710507210866700) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 972881979022901310) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 14227767336) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 136355548954736) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 7010456384819777716246) (lf 62129454227529) (lf 62129454227529)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 87969185267744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723052202) (lf 7969786155846221561878) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 6346382602072256233604) (lf 12214919222) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365801) (lf 119858981978166) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107619411) (lf 87967909806088) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 8191120068630932701216) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 16107044875) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 16643981376) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 101166881570864) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 136349911810076) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 14227865684) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 8781650055176219508748) (lf 1859779) (lf 1859779)) (node (lf 3293511) (lf 972888576092667978) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 1026906486007955484) (lf 1597587) (lf 1597587)) (node (lf 1333122667527872520) (lf 8412616112101741101100) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 59928551710789) (lf 747674506507681800) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177901) (lf 882787995705966614) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 1138752) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 109963645616186) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112149942421) (lf 909823886718533640) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164312) (lf 7969849211738563002400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972877321) (lf 9150359765465805717532) (lf 5972877321) (lf 5972877321)) (node (lf 4362575901) (lf 1026930672914923592) (lf 4362575901) (lf 4362575901)) (node (lf 999919527894007962) (lf 5903651734897633214476) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 104465953325118) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 954865381221548072) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 15301640278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 7969714097152671875092) (lf 57731273252903) (lf 57731273252903)) (lf 3391829))) (node (node (node (lf 319495) (lf 131948911853579) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1035922479141093420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 81369229328392) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 7010510430214329516058) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 116557292945492) (lf 3288473609) (lf 3288473609)) (node (lf 1515669) (lf 109957605818432) (lf 1515669) (lf 1515669)) (node (lf 65426780905495) (lf 104458973855752) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007709) (lf 7453250308979743342630) (lf 1007709) (lf 1007709))) (node (node (lf 120407194837147) (lf 85767678853148) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 8412670172889455689804) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 828753600296828940) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 130854232637520) (lf 3244331) (lf 3244331))) (node (node (lf 6510092321) (lf 1080973869248479272) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 1117024657037197408) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 8191210134026410508308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))) (node (node (node (lf 1400971) (lf 1080958476085461003) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1116992771199598646) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 82470351585288) (lf 16040714443) (lf 16040714443)) (node (lf 140753663541424) (lf 972878684917268506) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161191059) (lf 14630469643) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 14227767360) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 999910174259494920) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 7453340380972290916390) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 125358016593996) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 972878683977744396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 999903577860980798) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 693631316683603980) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 6125039690877872898070) (lf 57731139051561) (lf 57731139051561)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 102266124582956) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 101166881923120) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194661) (lf 891813891356016662) (lf 7584194661) (lf 7584194661))) (node (node (lf 139275) (lf 918836587893719098) (lf 139275) (lf 139275)) (node (lf 62125695672361) (lf 8855464076158700388406) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 855775192826560520) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 7969786161343779700768) (lf 958565) (lf 958565))) (node (node (lf 5838921751) (lf 16643981323) (lf 5838921751) (lf 5838921751)) (node (lf 94905178115550791936065562) (lf 8486421118188385828936) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 666609716033650700) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 1071957878195994672) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 94564442800168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342661) (lf 9150621005030519259220) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930430971973) (lf 828744804740546580) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195211) (lf 999917870841004112) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 102258474024971) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 7822338316140471222316) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162629) (lf 909804095508938760) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648379043718676526) (lf 909809593470238742) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1433735) (lf 109960223260744) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 96764002959368) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303956299993) (lf 891800692518862880) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972959241) (lf 8412535038512355262492) (lf 5972959241) (lf 5972959241)) (node (lf 35738356244527) (lf 8486529204579442917448) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869901) (lf 7010456379322219577356) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 1071961177267748926) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 5771886632) (lf 14966595743) (lf 14966595743)) (node (lf 98530627489893313900199942) (lf 16107044950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 7969741118750436147220) (lf 131407143526599) (lf 131407143526599)) (lf 3539285))) (node (node (node (lf 1630343) (lf 1105960) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 8855464070661142249516) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 693636807732150280) (lf 5436465227) (lf 5436465227)) (node (lf 62129722695761) (lf 6494019610548032061466) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219409) (lf 9060483158) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 954875276826345536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 891820483057057800) (lf 1777753) (lf 1777753)) (node (lf 761917) (lf 7969786164642314584102) (lf 761917) (lf 761917))) (node (node (lf 102815008776339) (lf 1035913683047809052) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047604256) (lf 112156629188684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034775) (lf 747674510937079820) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 1071978769453793374) (lf 3457325) (lf 3457325))) (node (node (lf 10805821596) (lf 112155958018088) (lf 10805821596) (lf 10805821596)) (node (lf 57729259987013) (lf 9150621013826612281444) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498665) (lf 891794095449096212) (lf 57731273498665) (lf 57731273498665)) (lf 3490145))) (node (node (node (lf 80999653353768227677749252) (lf 837769595577647158) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 1071978770998051014) (lf 909811792090447880) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974931) (lf 909811792493494298) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 786443) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 14630469696) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 6979977224) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 7969885243834116915238) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280084) (lf 981870487116922908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 7453376395475658784780) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375425) (lf 107759119499332) (lf 3375425) (lf 3375425))) (node (node (lf 1417379) (lf 1035953265466703912) (lf 1417379) (lf 1417379)) (node (lf 57729796874249) (lf 891789700288266252) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 7969714098252183502870) (lf 66527500509225) (lf 66527500509225)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 94564442964012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698520779) (lf 96765278486576) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 999900282413105174) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 109960223064128) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 999890383049900040) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 855785095008075808) (lf 8121147479) (lf 8121147479))) (node (node (lf 100065692762246) (lf 85768349745180) (lf 100065692762246) (lf 100065692762246)) (node (lf 104466155454618) (lf 8412670170690432434248) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066955) (lf 8781316788803793485836) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 7969903263730184568880) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 100059853537320) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 136353669906516) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426180) (lf 675621314945531924) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457357) (lf 130849266532432) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 109960223064104) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 9150503889449974857772) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 675621309442588680) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648378493358686254) (lf 972859989864153110) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 12483035194) (lf 1466515) (lf 1466515)) (node (lf 990910679573102740) (lf 12348686344) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754200477912) (lf 87967910199328) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1261056276323008520) (lf 7527109337371195686940) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 105015911309487) (lf 8855473093253559795784) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321693) (lf 6125039685380314759180) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 107764488405060) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 136347495432232) (lf 12819095703) (lf 12819095703)) (node (lf 113812943986883) (lf 14630518874) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941351) (lf 8191147083631627206676) (lf 135805726941351) (lf 135805726941351)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 837764098019508268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218125) (lf 9150666019036560490540) (lf 15906218125) (lf 15906218125)) (node (lf 5302214727) (lf 792716001010696200) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510992432) (lf 7969759136447480545306) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96767761850508) (lf 126453166162006) (lf 96767761850508) (lf 96767761850508)) (node (lf 101717107957911) (lf 1080976068271767616) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 107759119400968) (lf 5973401685) (lf 5973401685)) (node (lf 1941725) (lf 891813892429758502) (lf 1941725) (lf 1941725))) (node (node (lf 6862900449933387776138) (lf 7822320292945868685340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 119860458373196) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 7969759128750899150860) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 7969885257028256448574) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 116554004594728) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 136354743648356) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 81370840432660) (lf 66527500755017) (lf 66527500755017)) (lf 3424613))) (node (node (node (lf 112709673787525) (lf 100064618528822) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 8486421108292781178934) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 747685501624123400) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 972862188887408666) (lf 811091) (lf 811091))) (node (node (lf 5704491029) (lf 1117018061242564708) (lf 5704491029) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 136347495694400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 130849266532360) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 1071947978161913894) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 1026906483659112476) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 1080980466318360660) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 909804095912099852) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 972886377069412422) (lf 3506497) (lf 3506497))) (node (node (lf 1876101) (lf 1080990361923141672) (lf 1876101) (lf 1876101)) (node (lf 119310502125765) (lf 1071933685383413772) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960171) (lf 828753600967917590) (lf 16040960171) (lf 16040960171)) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 16643981352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14497161414) (lf 82471627128854) (lf 14497161414) (lf 14497161414)) (node (lf 15235375275) (lf 828755799991205910) (lf 15235375275) (lf 15235375275))) (node (node (lf 112710479093893) (lf 1035927978913873974) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 1116992771199778870) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 87966299193352) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 8191102054232423186464) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 15435874315) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 15435874368) (lf 1531963) (lf 1531963)) (node (lf 136354006204616) (lf 6272559594774731063308) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260685) (lf 101166479114282) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 125354795368476) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853827) (lf 1035944469373648980) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892579) (lf 1071933684510752780) (lf 1892579) (lf 1892579)) (node (lf 3211591) (lf 972886378143219782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 819740903148535836) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 7527172396562072010796) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 122054045843536) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 8191210135125922136086) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 131948912050187) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 1026922976333267002) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237843) (lf 101166881308680) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 1071957877122252832) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972877333) (lf 774704904257503260) (lf 5972877333) (lf 5972877333)) (node (lf 4094124077) (lf 1117002666804428872) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253867162) (lf 7453160222693544607756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 882809992917844030) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 12214255656) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 136347495694422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 828750302298767380) (lf 1892455) (lf 1892455)) (lf 3293521))) (node (node (node (lf 1613957) (lf 9328918568) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 855765297221763080) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 7969714100451206758426) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 112159514951756) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 918844280247222336) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 882809985133166600) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007707) (lf 1071944679627227168) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 900805692213428252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844126878) (lf 136352864600136) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832853197) (lf 8781370831999322030092) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 1071965575314260038) (lf 3457321) (lf 3457321))) (node (node (lf 6509830173) (lf 109957605818408) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 1117018059967332448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 101165002719252) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162463))) (node (node (node (lf 614411) (lf 94564442800139) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 954863182198341686) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 82468740972552) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 8191147086930162090010) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 119856096346202) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1035944469373550656) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 1071965570347876360) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 101166210678822) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 8043699236229295472668) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 14966964382) (lf 8781442889593360089100) (lf 14966964382) (lf 14966964382)) (node (lf 3440955) (lf 999903577189777470) (lf 3440955) (lf 3440955))) (node (node (lf 1466531) (lf 6443155496) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 666609718516678668) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227497) (lf 7453178242589612261398) (lf 62129454227497) (lf 62129454227497)) (lf 3309929)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 7822257251347178405932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 972865488697360416) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 129757540335786) (lf 8191147084731138834454) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7526974222789667537028) (lf 12214255627) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622121) (lf 1026920777310273590) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 765703198936973320) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 828759099197227040) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 16107266160) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 7822338331533634011208) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 972878686393663536) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 900814488306286632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859747) (lf 1071933684510949388) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 999910174259544138) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8486403088396713525292) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 792710503452475400) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7969876227838769135638) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 954873081225707592) (lf 1433739) (lf 1433739)) (node (lf 131953275027600) (lf 7822338323837052616762) (lf 131953275027600) (lf 131953275027600)) (node (lf 121510599237829) (lf 96762392346632) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264583272) (lf 8191210140623480274976) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214764553) (lf 94568469331996) (lf 2214764553) (lf 2214764553)) (node (lf 4094009373) (lf 1035937872303882312) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 6125012663782550487052) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 972881985465417790) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 102260353220648) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 1117019159478976598) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 720657311219318804) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 581639) (lf 131950724382760) (lf 581639) (lf 581639)) (node (lf 11068532865973856059404) (lf 1080958476085887020) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 972858889278226440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 7305658335394219212826) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 116557293027412) (lf 5435957257) (lf 5435957257)) (node (lf 12349489300) (lf 1035937872303685696) (lf 12349489300) (lf 12349489300)) (node (lf 103367511432038939215151174) (lf 972881979022753800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007677) (lf 8191120071929467584550) (lf 1007677) (lf 1007677))) (node (node (lf 102814874558611) (lf 981870486714056732) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047702576) (lf 8486457149184428113996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 7305658327697637818380) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 118759604682840) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293649) (lf 1117002666804314152) (lf 53330676293649) (lf 53330676293649)) (node (lf 1646665) (lf 16107044960) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 855765300040679444) (lf 62129454243941) (lf 62129454243941)) (lf 3375457))) (node (node (node (lf 1663115) (lf 11543085063) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 12214337590) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 747682203089190920) (lf 14966972615) (lf 14966972615)) (node (lf 140753663525040) (lf 101165405372442) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10403111059) (lf 14630871130) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 6443155520) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 111057654333448) (lf 6510288981) (lf 6510288981)) (node (lf 3482023) (lf 7969849215037097885734) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069837) (lf 954848888681562140) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161633475) (lf 8855473095452583051340) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 101164465848332) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 891820483728162884) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 126450683084840) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 720652914447876108) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 6493974572352735019030) (lf 66528037642313) (lf 66528037642313)) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 900814488306450476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893214411) (lf 855780694075883568) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 909828289865531414) (lf 7584194637) (lf 7584194637))) (node (node (lf 253963) (lf 981886982677020730) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 125356540198966) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 891803990382395400) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 8191147090228696973344) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279781031942) (lf 16644137080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 112163608428616) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 7969660049559096819724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 855780691592855600) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489035404) (lf 1026915279751708712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377215173) (lf 126458065109076) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280644) (lf 7010438369321756573716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244363) (lf 118754235842640) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 102263909990440) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 918828888426643500) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 76971182751752) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143398363182) (lf 972859988790345750) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695879) (lf 1035937874518523976) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 116560715481146) (lf 1499315) (lf 1499315)) (node (lf 990910679573217428) (lf 104465953177608) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303956299961) (lf 891800694129475616) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1261056276323024916) (lf 9150404801462079504412) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356244511) (lf 8855464086054305038408) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869853) (lf 693631313797922828) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 891820490707484740) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 6442975272) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 16643981398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 747678908983590932) (lf 131407143526567) (lf 131407143526567)) (lf 3359063))) (node (node (node (lf 2751537157) (lf 327691) (lf 2751537157) (lf 2751537157)) (node (lf 11611234445) (lf 9150611975841031946284) (lf 11611234445) (lf 11611234445)) (node (lf 5436465223) (lf 720658405899026440) (lf 5436465223) (lf 5436465223)) (node (lf 62129722695729) (lf 828755800259641370) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10805715085) (lf 6443155467) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 112155958018112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 909834881834975240) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020074998952721350716) (lf 8191147093527231856678) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 120407194820755) (lf 1080949679992602652) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187618913386528) (lf 13690912844) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690034767) (lf 8781397853597086302220) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522861) (lf 130854232637544) (lf 3522861) (lf 3522861))) (node (node (lf 10805821584) (lf 112156629106728) (lf 10805821584) (lf 10805821584)) (node (lf 40136939708425) (lf 126459138850916) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 891794097059708948) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 81000833945388945089052676) (lf 100064618348598) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 918834385313693750) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 972862187813158920) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 999883785980477466) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1035953267949748324) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 125351037239360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 999917870841004040) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 8191246172719034187814) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 8412697168098940895260) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 136353133035596) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 8191246158425383026700) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408193) (lf 972885278631592004) (lf 3408193) (lf 3408193))) (node (node (lf 1876131) (lf 1080989262411497512) (lf 1876131) (lf 1876131)) (node (lf 57730333745161) (lf 76974068989964) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 8191075027137100775446) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1026915279751872556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 107760394567748) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 101165136936982) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 109960491499584) (lf 647215) (lf 647215)) (node (lf 91882494582086001678942224) (lf 136351656640566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632900) (lf 91266444738568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 891813892027105312) (lf 8121147447) (lf 8121147447))) (node (node (lf 100066162565254) (lf 1080949679992406044) (lf 100066162565254) (lf 100066162565254)) (node (lf 104466155389082) (lf 8486457146985404858440) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066907) (lf 5903633720499123699724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 972874282441506864) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 900819985864507432) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 14630469718) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418583777348) (lf 7010456383720266088468) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3490125) (lf 999917871512141912) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155205) (lf 116553870016523) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 112161729380396) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 720657306387382280) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194343) (lf 999881587628425238) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842271574581133446) (lf 13422362635) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 118759604551688) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754200477880) (lf 1071944679627030560) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 7822257242551085383708) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 9150620998433449492552) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 6272613637970259607564) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 108863999836230) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 524328) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520195) (lf 125358956118106) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 792714905257377812) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 1138699) (lf 900814492534374444) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 131952938975276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 101165136265224) (lf 6375989323) (lf 6375989323)) (node (lf 13577312604388730732592) (lf 8191120065332397817882) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 136348502523990) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1117004865827602496) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 108857020432392) (lf 53332287348809) (lf 53332287348809)) (node (lf 17181802716) (lf 909828290939273254) (lf 17181802716) (lf 17181802716))) (node (node (lf 8043492070650799079562) (lf 900805693153017884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 1026932871938179148) (lf 5033746499) (lf 5033746499)) (node (lf 14967062734) (lf 8191120057635816423436) (lf 14967062734) (lf 14967062734)) (node (lf 3359031) (lf 8191246185913173721150) (lf 3359031) (lf 3359031))) (node (node (lf 3422871587) (lf 116554675683368) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745223) (lf 9150666050922397696102) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 8191327227616722354196) (lf 66527500754985) (lf 66527500754985)) (lf 3457381))) (node (node (node (lf 95118293082253) (lf 981884783653765174) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 792721498568917000) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 8781650062872800903194) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 15301640203) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 786496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 5534689831825006821388) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 8191327237512327004198) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 1035913683048071196) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 1117009263874195540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 7969903243938975268876) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 999907975236288582) (lf 3522881) (lf 3522881))) (node (node (lf 125355869618308) (lf 1117019159478976552) (lf 125355869618308) (lf 125355869618308)) (node (lf 118760746303684) (lf 720657312494387220) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906463915) (lf 7010510428015306260502) (lf 15906463915) (lf 15906463915)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p31580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41da817c6a3205d1bb603686ec884701bc211409380d2024a048c0690121085e0298216843f014c10f421b80a6086a10cc05304310876029821c848701b41214fc380da3f0a1e3c055078d04860288120811f01a4047408d80d2023208ec0510239046e028811a9f6b01ac7da415f80d6057a0aec06b02b9058e0358162879301541e443cb80aa0f2a861c6a320413f8e1b48fe29f57014c7d550c1836204660288118a17f163401847558ff21d5285ec1b1023f014408f43cd80aa0f3285dc1b50acd42e67f88566a16f189c12f47718f961dc270bcedf05a6385a3ccc7730f3142d60748030a16706c405f50b183c607fa3a5c3db20ad1c4e3a5823481431c4c050489b861a226a857c3dd215b194c24050ab8c9e18ea3c2c7850ded42a602480670dd2424a853c7810efe0d5a852c35f08251cfe39f80a0a06f09ac81b48118f0e1e564088794a14701b413b80be8e1b0124050870d101e1bdc02e80052111428615280bea13f194c502509d80a609e405f509b87d211fa84cc1a500c6426243ac2d310e9426607282d32099425e05582aea12b00d403c509388aa01241af83dd076d1c4638880a0a1231e8424046eb8dd601d2388c7110df6017238bc71701413f562b78fd4a11f1bec3d246e780921b9a846c295052e26fa845c70d0141422681d82088ffb205c3fe86828eb71bec3ad48d78ade235a819c0b9016640ca843c0a70172421631d864d055d1cfe39f820c8edf1fb43b7508381ce0b3a3a7c7cb0e9d420602881bf023541fe186833a8f1f1dcc3c746eb8dd60282387c70f01413f5605084831faa1c3283ec27d0cc941ee8338356a0f303641534231861a08c283bc531091a155428950758aaa2f2282ec05320b941ce13d8346a0e30194118506f8e8e2022836c32b05260d5a3b2c8170ec941ae3d487730e151c263a787cb0e1141a606c825b054d414e03480d904b6414a833c8050ef1419613c8216a0c71abc830c6d71006205c40a47478ff21d1a82fc25f03fd1bc637887b2a0bb09e4819505b8fa615d23dec8170f791dd614d834e8ec71d8c4108774900b201c40247158e2a02823d6c8170f591bd61a786f50ec541160dc834aa07b17447e047ff80a206f481e474b814241143a5473b8ffe1cea37dc7ff0df541663298638a09b012c050904d022d410641087628e07204438147598eb20a7a7e2c6830dae3f143fd47d98b321a0c82087d8a0a700fc046504b80ca01340ee905304661ce4824c8110e951cfe825873a8e6f013482946eb8e1a203c38046e98f1e028437587168dcb1cdc39f86e50dd21bdc3c690488f131c4405046e781421c3438886e50dce1bdc3c49049a092017282bc0a1076e1c4482ac7ff0f11414e0ee8208a0a30d7c26583baa09f0a1402982df20651c663ff8718a09b1c64825c7ff0e211d76374875ca093001c1db47278fda1c9a821d0430e6d411e40787368e4720443914785901e1e12822c8110e1d058603581608e7b029c153411981ce046238dc71b0fda1cf2821c80f0ded410641087faa07f1ba439f503d85c2046281dc73f01421ba438a5039802e00ac0ff416580d6059281bc1dd040d059607781648eb302843ac880f0e1940d602982852067078c10b503186061afa3fbc053050a078c10c46ef8dde1fda1a2c06b02c90d0e1a280b906851d8605d83468de7152c25a41ef8de61d820f6c1ed03de1a42817c4ff0d791bc6378880aa05b14f40e385748eeb1dd41a8502b81021142814c69b0bba1ab2813c14102e940068008762a04b0adc1675019838240641a350238d4a0c0c36050218dc21af237ac6f50ee9407e14d8a54a03b079401f81fea0371dd43afc8210ebd406605e8566a02f07041a450158f5a205c3e85013865a40460e483508d631a4c358500f8a8e1b7a806c11505ad402e39887af900e1eba3ddc7bb10421cb2804c0f50d211c7e378871ea00f010c0ff50058f56400e41087baa00320844004fff81b60a9a3dbc8210f6d3ff635084e3022a1342376c28104850a7636b88190dda1f742cc41cb853a072c1ab4ffb8c4a151c20e84468fa7201440387d29ff3169436e84b49fef1a5c26c8487093d3fd600b802d074d079e0f38ce183ca0c822b1c3690ac50f7e1ef8cf107b633821efcfef19ea0f7c66f4ff3814e02ac2b24ff1815602ec0e94fef87e20f6467243c580aa0f127f6c78b1fd71fb438d4fe9816202dc0184fe78dae1f7440388189fcb079c0f486909fc7015423483c49fc3015435e86a307993f7e23980be9fbb03b424c4561836a15827edc6a30d851f1e40787c683b3039c08641d583b2029c0ea4fd98c621b7a7ebc0db055d3f5640787a09fa709f4325456380de11a4211455f8ac602ec2af4fd18dae0d3c40a88170eed3f3e0fe81f700613f3634f84fb0d613f2e2a786de9f9314447e3c6d70f763f1641088129f8707ac1214fc18d261abc2cc8fbf90061f6e40b87da9f7b1b1c29a861f1f77092c7dcc6d70eaa1fe440d4fb78d261a7427486b09f6b03dc0af4ba58d161a1c2e485c3050e085a5c4cfb51712136c5d24fb589c213b45be4fb38d261a7c3584fb195d20cac5214faf8922124c0184fad8c320a5c32f430f8d920ad41998325061d3eae0f5827f043d3ea629886c70aaa12342884fa78c2e14ec21c4fa5852e18641254fa3840a08a2356c6930d59) (ReplayFast.packedGroup 6 0x17a42f18b3ca3d318548dc51e78bae17742e88b36a3cb178c2cf8fbf0d5d478e0239106a3c310ac2138d0ea3bf0cac14b8fd0a3bb19748edc6ef1011476668b812d19fd475e30886250845475606b8d14a0e300d421580768e13091c03a870920e103960d180e50289474e13d8348a11f423c24051d18faa206a8e7c06d050202fa8e6c5632397189430551c981c2039468051c781ea0d128e2c0470061470e2c491c18d4e1a428dfc08304bd46f60db80ef0241469623491a48ddb0c5c37642b181b20242154c2b101520aa28ddc54f0116065a49fc93f065a2a928dcc57d0b3146de24384d709411f662be87d8a36b1b8435f51b381d205728d8c72f0fa146be1c884bca35b12d434585a4a3570a041a451a98dc2469e31086dea34b0da41e351a38dc21b7a1d7c6290cdd0e961d2801b075d468640c86ef0cbd467e0208443233b0d8c1d3519b8f66206a8ccc5310ae9465e2a2848f096d46560a990d6a3271eb43ed85970cfa127a8c8c53f06fa10f28c7c48f097546360a98194a3171a2c2d2804706ca0e9a8c4c2b9230f08f419051858b0218228c1c331063946062a3841d0a4945ee2a4917aa2ff1ccc40d517d86ea12d28bdc1530a4d3fe61cb8ff8a2f31ecc40586b0a2ef1ebc250517585020d1a8b9c1cd0af110ee23d8617087545c608384baa2df16142c18030a2b314f48ac516d89da127c1ba8450a2d7123c29250a1854642828a8c53322a1419e8338350a2d30a5c1265167847a182a8b2c6d70ce21ac2830d0610d59458e11e831aa2c31e743e0515f847a457615c831aa2b713fc810515980c601841969157839205da8aad0770f7e454e40286b0a2a3122428a504585020c5c822514f809a1e3482a903f0f12002c104514d80d2035c05f4e738a8e14aa6f5c36107fa0f126f2cde5034645326f2cdeb1bca06ac7394deb835206940d68deaa29b069c0d28e269fdb1c0c3c34785876e1e1402e480f8096132c4078fed022d452e01b80cd044e0fbc02e434d8b0e182219cc267069a1c543b883389b0b36142d78d74a29306dc077815ca28f18c422751458a3e3ed28a1c0f5057205728a0c1ff05760b3a89fc0c9007610dc03c50fd8c4643f289ec15d02c203dc29242ff84d6077418682d305fd44ee0d881d6a17f06cc0eb50818382159a7c7c58f217d3dee07390809ef33dec22c84631ef13dee7c784571ef544e62da85bb0d2144de2868568a26b01a40ca51338a9a1b7a898c36d06d61a42897c06504da1c4c38b80110f1e0ed2389c06504da0c343895043a086082270bce171e5544b61b383a685ff0bfc11a512b89121442894d043040d449e23783cca24b11643c9512384fa0ab431586630dbd4486312860ea23f406c1a7511d8b02169288dc5310ff542ce02890b2a23302e40e851178a961b7a88ac30d034a0512889c2bf064144463158fca9fbf07047ef510f8c9644362c3860ea2170d6c1da51098c8202fa883c3670755441629f86d6a20711cc86e510184ca16ac87fc6510c6d3f7e1448fdea1fb160430750fb8b0e172287cc6210c1d43de0de90f581ce046a879c43700ed43c62a584b6a1df35d42d68d82a1db0b2434850eb8152029c1a350e986c20e9a873c02f0751438e3c987170dee1e3c87150e59fca07fa871c05d21c3001c1da50df8996045a848c79321214376144864aa1b71f2c31c50d986c20f3286bc2b90641435617090d3837a047a868c5a70799433e37d805c8e9b11c41b083c685ff0bfc3a650cd86b60eda865c77f0dad432623880bea18f18543eb50af8122153c0c850a98f4211fa852c6250dbd426e7f3859ca13318bc7e5509585c2047a845c3070681422636b877f06a10d9e1b383650d21421e0d38792a0a30a241a4504b8dc21b127f7c81b0faa15ca17fc73b206d0bde17b868905fd3e9e23390869f4b0134844473f809a1cfa410c0d5215d207e22e90a88dcb013c372423180ca08c240ec0cf2135205e03390a4902b09c484c480f88be4142403c06121291fe6135904a8fe30fcc7f7405d80920172288c6c70a21166e34a859a8b3b1a542ce414580c60512103c04d040d01e6030807884670194119414780c6051a1dbc04f076d01d60308074881f019c20743b5809e0ed21ddc04f07750ee602783b884170134105420f809a083a104c04d04110836026820c822f012c08b440d80ce1032208c067082101de030807680f7018403d47ef88f63e9a251c6970945129634b84a489431a5c250423580ca08d2209c06708251abe34986ae8a2b1b1c28a45138d8e144a18ac6c906290c4e364831286231b2418846b38d261aca24fc697093d1fb61958fa48b3f1a542cf45978d2a165a2ccc6950b311ee640387b88fbb201c3ee47d7902e20523cdc8170f351d4640b87508e5f205c3974793901e422a3c0c80f0f251dfe3c0877e8ed71e043b547578f021d5a3a4c7810e911cd63c087348e431e0439047d58fae1f523e1c7d70f851ece3eb87b28f3f1f5c3cf47918fae1e42399c7d70e651f963fc87e48f3b1fe43ce47df8ff21f7a341c8210d051dce3b987f08f9b1dcc3e647a98ee61ea23e5c7cb0fdd1f9e3e587e68f931fb43e446d7903e1b5a40dc81d0dad205640a86d69027204c36b481990361b5a3fdc8190dad1a0e3fd8682a18b0c340d2826d067140de0269036a0cb014c83250778d8e)) (q (ReplayFast.packedGroup 6 0x377602a83dd07ea3d120f0c1e107e60fd47c341e19efa0fdc7c041df83c2077c3414da78de21ab21eac3d519b136562be859699170f5c7ba45cb87c637722e3c5cb0d0a171a46ac0b3119b02940eb48a1883a1822443c5210ac92206318808b08a121ee1af840c90f3151436f487780aa32ec1ed8cc29063369c41888771142045443d84ff10f121ee43b88a1022a221c09281291b4e135402a850308060dd444088cd1e0a21ea466c48709461eb43e888a291033c1444048a38a7215d2450c88710ee049409488311b4e135402a88b111aa13fc20188cd06ea14e42ba9015094921de4438831016602940eb8da709aa015443b8efb253e04bc27f840311420dd494e86a1090e49142514785802200143c24877816602940eb80b700a221dc2b38df6910f221c02880b3016e159c63548879916045445188d5110e3652645c0b3014a075c05b88770ace322a43bcf0510ed20c60598831016e159c7c452a380aa014463683db18c54a5e02a8c8d07b6321291ec6290b4921e67828878988b01446224f8b8c2a48da7c4c0551f163e241fa8ce29f170f741ed8cfa9b4f48f402a8f8b110e4a5c6d380531dfe08947cf52979b4e221c67b523d9b4e20c4443805519ee0f747c24fa1890e127a7c5c40710793c16352830325213bee02888871bed369e02a84071b4d3a1e14d83568eb71d6c14f4e0398ba049c6214da79b4e235427c88b09b4f138c27388b49b2b02cc05281cd03ae322a62fccbf0256317a622cd951b4e3114028812318bd369e0288c811b2b369c094812f1b29369e6d381251be1045e107871b022d221e05b80b30acd210e0948ea2907331ac41c8c8a906302dc05980a50ace221c41881d7108520c618188309073048c6284831816602dc2b38e03016a0d2443b8e87106220e2743c05118d60b4c66848319c06014441882251c7d210e0288c8b106237da41cc843039a20e2443c0b3016e159c95192a51df6221a6e2ccc11c3a04946e24887816602dc2b38051110e48f446d48318166029409481d7252e0c0c4184e03816602940298051193a380c09481d71d0d3bde7c58f031dee16a47824f8b9f423e242d58f8a9f4316b42d78fa09df701540298f9b1efe16b477d4f439e8616bc7aa52a580aa014c35190faa54702d4059805300a20bdc35282fd057e0d1a950c54902a6064243bc881039a21da94fc8b5039a227294ec8d5039a228a71cc3e31c714a6e1108f02a53331f41118c7e9d0308941138e80a52f014c7438c8b044a3b1294ac253054d4a4e2a486de9b47014c6d78da3044a30fa467cdbf188608946d848a1919e07344504e9f80aa014470a8cbb02523a7a418c841022a20c2948c05300a20adc17e528f80aa014c946c57f0b914a2e3db87cea513181430385c28dcb1b94104501ba0360d42943c2bf06394a160db811aa50715240cb528188fe433e86787a4a4ff11c41e3527d9d320884744527b817602ac0eb52798c8e49de2c385c28e13110c0a2c3630845003e0f6821680070c341239277028a000c0078708a4ef1ca4393874f0e0e08c40028074a4eb02347e58090a4e7143c0a35271835a09d419d470984c61c22937c04b03561c52936c3710d2119b6135820e8cd319a436c866ca4d703cc09052698352045a933c7730c6d49960e69263a0ce1aca930c0530432009c05f525f90061f6c2cb47bb8f7605da92ec69b0d59496e30d83790bd2165a92cc1b3239d127633e849d0b39495e20e844ea4ab15fc2d2519d8b4a011c8ce52538c62022c12f525187120e6c018524f8c3a0cac1498250a49b0104049510d80de01b4886524b99263b6c1eb8edc84531f8c3a482288feb1f743fa5249840a3b9a821d04300b938267048ed105a63c2a923cf071ade091c78952458f561edc2685243816202bc037806d0d0a1a8c91752418a8203f490d4fc588f2196a716c57d0d2a3f12694c06f00d615242944d259c5a34a42138d249c5b10ac2178e2ca47f1a8c35f523d822a387291dc027042d48e634782cea46f47442ba52358f66127a919c6290dbd48c62a7844ca45f183c30886210c9548b6034806d216d48ae034806b0a9a04240ca52298c761f2c38a522780de01b487e5225a44a21242e8884aa44b177c2f588f6a2a7454c3fd5223816202b4037806b0ace14a2910c5f10d5d4816037801500da009c902521f8912128290ec06f00d6151490c500d8d42403290dc48709ba128290cc48f0a55485e2f388509c8720643ef85969123390c448521584be02bc05182aea427443c3065205a1fa07fa427c5eb0bc6213a6b4cd691cd1367e034806b240a367a16bc69f05ad48169028da902da3502721c3331159367e6cf8e42a423185c40d42d785ae1ac40f7c1ef1019483e37884a0a41b00940568120a2ef45dc3fd520ba336127a904c6930d5a200c903c7db0fae19e42cc4d9f9b3e05c469a520582d205ac6864d4582da35126b4cd6902d63a72901c27f03d60862900c27923f52786020809083e727844e98379138507c60f881f30d2147fe3de87d10ae947f603282630e2947ee0f18218a3f311741af83bb1022104a8fbc06708be1e4a7c8c2271dcd3aee13881ad0f113ae675d8f910ade3ae275dc56b0ae23aea8fac0db036602fa8f9c0db036a02fa8f8c471079547be13b825323db079412151eb805a470c7d7810c967b) (ReplayFast.packedGroup 6 0x14ec2988b5a93071a9c2c5869092f325e45dd8537130525e6298853d12f14df62a5808726f70e7c2285379a6f214c429d8b5ca6f32d9429a8bbc96bf11dc2b9495196be14d45dc494f929e14c44a850618d2641829bbc68d06354dd682d86b0a6e70dd425d53719f7e1ab29b7c07322ad4db63149254a6d70afc19e831aa6d34da429d853d12d54da65af854312f94d9e9b38b650a8626129b3c53b0a7a25b29b2cbc90a762db29b1c545091e4d86023935f808612ea8c1c13f23054d765c1853516a54d6e15f86a50d214d6630e87d6a46b48d43f0502b8a9e40aa98cd3190d594d5e30d837d24154d56275837b093d4d4e3ee8778a6a3011c1d5534f8912482a9a6c37d23254d2e10085c8a69314cc29f853916b14d1e506811514914cb699687e0a68b14fc40c45b18766177427286b110121f942d8503d8afa1a6c81e4f1185263c4283ed07d0cdd4d0e35382fca6831dfc836533f8a461a4299ec0db22320a9a905c69724154cee08a87b50e4204da99cc03f01254b662a492d8a4db0dbc93653378dc2199299ac5c70cd20f7c82e5331817a02ac9985333851619ba998c2a7264d4cbe01f808ea4bb072484447358ba249721a9c7350efe07241968321063604fc198915706a601c4145825ea65b1ecc252532b8d3a2bc2994c1c920f54c9e236866aa64b125c0ad8526a337186c7184bc7a33612925d5cbc709ae2eaa991c2bf23854c865468fb317894c7e15f833f06354c7618d81b902bd4c6e044825e9acf361c6b386591b1d4c6640187bd1f514c5e2fa85dd13e94c560e38952a62702ec1a447d38aea1f4c35650b580de12d425b836321694c462a5839f22e122f62e588bca61f172c45d530d83720d1a7b8cf7106ad4c0630a9300a61700ac1a2507ba0f61ac28b6c54f10061eb48b653098f661f827e3cfc722a10dc61b883630b494c1e1c99254a60b06dc077815ea607178c32e53018bc64bfe3eb92fd90061aca97cc57f25f14bee10b85c6a5f31a8c2e14f119e1a3a3c2b78f108fe3138427b8b1883c307843f8500589124544802849ea5ef464c40152f5a0061f3a979c0b903ad4bc63e986b2a0231ddc80852ef808e1142976c39508a14bae8338fb2a5d3185436b51a185364682940c8030d5905d68058174915f172c4574ddf839205d2593c4eb09da135c5934ddb9b5a376c2b78ddea4fb033c940400384ce000a932c4fb24c91c4e0d287129c6317447184e819d0249f2924c5df24913aee0268eba901f06ac407507f84da41fa410c45b1041207e067881e9a8b1a746a250278652409a973c0db22750f561f183d4a4e7069c93952578a8e495a59ec5d1167943ce06490f2a3eb09ec8fa52e58c5619ba118c26d04614b6e22e8816a563152496d52ab88aa4ac294ec1bb255503160dd929c807300e406248818a9e2202971c1b102354a160779284a3d3173c8f452e1838241428dbc539236d201e06188069f9b1a4c7e651858c4646128a2c1bb22893f0e13f8fc2918714c429d88c2a5bf16bc37252dd8cfa145296dc1530a514b660a985270d1e0c8296bc47325ab0a0c05f52d388de37aa968c47b0ae54b3e36388eca59b201435752cb83c6085a964c2bf05f14b1e2ea861d23714b1613c821c8e8b08ac8dc87db0e891e160f1821a84171e1410551d7a3ae182a723c65f23b61aca4a5c2b906391b963c286e48cdb0774336493f927e0c94194894a9a8b136c24384d282d305a46a28e46a57b179495e52c38d4e0f22960c5e50bb217bc5ea4f8987ba38ca1efc6a70afe170a0f0c1e107bd1fc60f08cf50fe233e20f0cf8903c14afe95e8b390be2272295ec5f30bde27e24e0c37d06f6270295dc5cf0bca178c59f51e79672479c59a52b983ca07fa95bc05b140d4ad62478526a04f14dc81352b38b1600c2958c35d084e1032957c32106954ab607b852306894aae23588868fff03bc3ff52a98c4a163420d8608a54f036c0eb52a5837a0d22951c27904314a5e020808ca51f137427184e9171538e630d85969c631a6c2be925f0d5d337e30d8fc09933153c0cb45cb80a2172c64c92a318cd326666f85cb00a20f7471c48db8a9612ea43bc485093d21062998489093d172e94b8e3110ee337c2e58125079e142435c88310996236c46c8cf50bda210246dc053251e236c67a85ad19314a1e401853309124a1a94bc5cb0246337c1ee88d5252d4a7e31183a8a3a347442bc529d8a42057a822c2d120894a1e3d6849e9a731264348416982e205a469c501586ae15e47b8c7d50ef93dbe343868f060138c680a8cdf8b96337c092805500a238c279bc29706560d5a719ce3307d20fbc7c04e339ede0fd47b84e319c620fd47194dd78a8e1132062c1710189375612b808c818b031403b4cdf8b9601540288c630166029409181d7190931361f38cde87ab0f6c1ea4c4990121aca2e5c877059a31246ea85cb1899375662483dd07b6314a624c0551e6e375462483f51bad3cde16688769bbb1bc435948e18aaa238243bcddd10ee3cdc65e48779bba0f7443b4ddd80aa3cfc02a8ddd19753cde1f18f4a87a70f4c65d83ed1e6d0f4e1f083d31971491634e86b0a02b01547c483df202a0f6467a4f8987c23e2280ac05507be33e27c4c3dd07c63e5a7bec1dd1f491cde135873699d318b436f4c3799d210bc61b4efb82a64a1a6fbc533243d))) (q (q (ReplayFast.packedGroup 6 0x93c149861f13b51c2640287af0d624c844208b9c8c8b01040348645048a524499a87090c8a09148cf857f292707dca3c546ba8d6372aa3ec32706562aaa322c04100d252440fd8645266b0e741c789e1014a07dc57551239f9e51d4a3e4645a92207ec3848041292a0e9c04086450a9e41a489180bd26691916a4881fb0e1252543348645078a524aa4ac361292707845195335878a4cd2a48c7090a160e740fd89e101b2523e31f8668a91b1a9c6558690a91719bc83e9078a8fb03fc16747098e1209142d081f728fa467ca3c547d808201a42a6839d071e04244f093bf014a02ac06c80310cd20544211947ca913187c12854879682177c4e85485934e26c419989bea8f318a4a3c9184a73313ec9cc548385260922a0cd4172831520617e947f81e61a42a0fc9e5108227b2384c04100d207ec38480d901220a9c2a7839d071a02d405c80bd078e3f3c07f850b03ae4e442b381e101de28aca0f8a16a8f70f6c1fa8cba8e1307ec02080690c5219a433786db28f6467c1b1844308da278438480a502123f3c0a893bea8fb18a42c0860f03ca51e2a3dc62903f619a40fb85a128f14ef69de8a60a8f3183c3218242a8ef03fc018547585760af40184cab858232aa656ca53149615545244cab858600c2070c22301c1203e78d8cd304423bca070c225195a32ac62e8c430b5a0384407547398da132c6724e3f9c7e327476bd47513e53276a398ed7044e3272a3ac9eb140e45544f65473844608946594e3f99f638fc0948ec4a8e30a1c10c546f88e619a2a36c53b28215086a109390a82311dc2bc4b5f82a214aa590c5390a762d4a475c333064a4baa470c8f311c223aa57eccc311773c4c1108ee6916f20f445b85df11752bae2a68faf0062040425b4ad19006202c3d687d515a221045918b5316be2e32568cbbd16ba50442b944eb96422b4457584eb15f92c8659084f109da2b32943cb0d160e2b4c5768af5250e40a2a35ce25024a333aa0fcb19283e376a58cc4ef163151a60c686dea8cf022c9185465864a0c52075c0eb01da1a42a2ad4551da208946535421836a064203dc40f284201eaa31c54f228d51862a48524a8bf075c0c7545da82a468c2a48422a8b72a741998ac28e2707743895459892e149aa2bc69d0d362ec2a2ac223044e324a565d45509e62b2aa2acae309ce2b22565c4dd1595514e01f8090a8a311bc20353d5891214cc9ea544f8d3a2ed2a26c1530a55512e05480a7069151261b083c8a88f174c5ef54458d0e1722a21c5e90bd6178c4e654418d4e1712980c69526014f569ea8812a87f1e543d1543d8a9a12da5d0c4e9174150ee345849127154ace2c492b2a873260c018543782a60c72a1ac5eb13e550ce1c584baa863011c1d4942f805e07fa624cc490b3150b608a8df0a85717ac4da515589c24552a14c7510eed509e14a822ca84b41ac23f5423a6122102a10c7810e0131263ef8c48a83f073464481251be9507618282cea8371a845d44b1186fa0dec58854138606504a7edc3031fb550665de85331719505e29c8531170550562a79406a0631b843529030a3ff14c427191ff1f51504e08482cea82311dc595540f808642c28e8c47b23a15036195935ca8170494706540986ea1672a03c62b2345501614b8fad27db4fb41a747f58fea197aa01c1151c2150060848196a7ff0cac7e850c980aa432290cc54d02a648621fdc7e10f220fea9fec15327494fee89883cca7f303ec26a84a0a7ef0dd491e53f588f210e29f9c13f20094fc6143800e963313e42718b18a7df13cc26e8b24a7db1bbc3bd51558d3a45529f2c2930dae3f443ab833127ca092a9f5c2931f45391e2f8829b1c8d4fa6079811ca7cf0cc49f2c22f22b94f8e14d8a16a7034e047d45341865607349a086d6a7c30c0c36153df852a19729eec47b0be20a5472353db8816111a9ecc40b22a14f5e1819024a7ab400c28953d3839a48da9e8c34922b94f3e28186c4a79b4efc9e5c04103293ff624685551ff94f261ba8840a78f49442d251ab864246ac18e53c5852e19729e1cff7143a0a6c4ca4ff7852e3fda9e0c1e30b913fde14a89b69b4f1a746d38ff6a6bb07341ab5349a6924d729dfc191032a035c04853bd9466177452d53bb803200bc1d353b98cea482a9dbc57f23814ece9d985dd0bbe270a9dacb6506ee2cca9d9cb1f0bea278a830c61920c14ec614a824a96432c845724b2785260d3a590c4f71591105620a84468fe311ac2b344d989b22c9c3f88b20a00b14cc8024b8b9f2e3b0c2b78f9e89cb4e5418d44d989ca4ec426c44e596f22e2c2728b1aa763136c2788b2496630f142e344d9966213645d353af9c3632fc0948ea096432dfc26f8b20a75b1a7c34d8a9aa757046c17b51538d26454a9d4c50909694e9e36c85a4a74b4e4418e93a3836606429d0c0d905554e7e3de8514a73b0c7418f806d27294e6e035806d063d4e6627484fd16493aae7558f670ae23aba755c56d0ad63aaa9cbcead1eca15bc7b45395858a0b1c018513580d644d29c9c1d703254e460c8819501ae075a8b2c80d22c92a0e34e869f15054e3e18d86030d214e3631491a2a71717242e2938988e20f12983c62f260d4e1e09f8514a70b1fb43aa877b069d4d3e363934ea7071f5c3bb8356a7031ee43df4ddf8a7a377a9bfc48d0a212eee2aa8a8896b7) (ReplayFast.packedGroup 6 0x15048a9475b819a1d6c02e51998aaa4662378cfa10de24912a85c455090154262a080fd0949541e18191b4aa0b178c30a92098d2a482433986710539540e0849024aa0315248d153338f6a1dfc999835694a304248cb4a45948a13bc5284a4189f613d45205413856e504aa7fc54b08a153f62c385c4a9f73ebc25a5327a64e190430454f9884214928abc2b50a7a0ca48ab83330e5a410418854f7808e31a245dd455117553d62d785ab1e8942b606a90aca9e7060c0af471180921c428e6c369239a161c1e654f188ba0d7c1da50df8356437aa77c12f0252364aa76c5810c154ad62a292b4a9d7033402e4335866a0d3aa74c58722cd539e0a9868f0639539670984cb1e51538e29d87d6908738744218cc0a9c33cd42d78f28a7fb15249fe54df88161822968c53b25a153760a0907685ab0ad416a54db872e48f27f3cfe71c714dd629c84ed26e9476e8ed86aea9b304940918c8ca41f483c35654d7856a0ccc16a54d5857e458aa69c1151c09534640187ad1f41533e8b3823d26ed459e3139166a99b16fca384ddf865a377a83fc1a520fd526e2a4949a9e43188479054638116518aa26c54928994b9637092e4a4af189492b54598a925162a65c0e725c547ae01791eaa25f06948974fa784ea3e9a7c5c2c50635112e34a8f8a8673067c19c444988961b7422453598d2a4d62903c695240d532629a87faa98f01147fa810ca98b1f6c2cf54c385363f42a60c2bd059d419e83386aea01714dc24480fd0942402c81354bf84fa47caa5ec1c90a7a15d2a5dc041008a063a2e6c60b1f86173245ec06b00d222f2a5cc06900de113aa5bc06b00de14aaa5ac45f0a1e21eaa59c2e30d21517e0358069014602b4a2f54b18d0e1a2407c54af8b060e3c2d24003818e000a9a7c533269d52b6097812318b916f62de8690a95707041a354a98d4e17223a9d3950ea501ee0fd807a8ea715343a98030a94f02a49795493835e0d12a48c2c3068922de45b8b0ca91f06cc0c754118062053c9ce512383fa448a987c17d2617252c0d991aa916b0adc8e1407b80f65044985930f0b9622d427088b0a823136403d539385d21a4297fc643292a19aa466c3b3176d038636386c9157501ee03d92ff01c204240ca8197035e2334985d2ff01c204249439135261650441ce9392a8234a1c25d93b389263f3a9c9c109250e065c89a8fcf10be526c93d8422a617528c7e75287871e124425d4f218c7e182a03dd2ff01c201ec9878f2126da18fc94381fd03ee4614a518c689e432c345308a0705262d1c5e892ff01c22f8c2f08f210c521144149838d0a163c8c78e83c703c13c865a38b7708ee524479052878b0218a431f885f0c163f0ca4c5005836643ac0eb4f7980d601b41904ad1a616090a45ec0a3015a4e4a322cb21171a14fc5b2407ba926523c2c092ff01c218a445e807b0b4a07f40fb885f06ea31a420591a501fe526c2858195027e07845919005165501ee45e92ff0c521604a4980e102ce0ae4a5181fd0b4a07dc1ba8c6921fa01b4018844d06b20d9c1b083650d3251343589419250e200c56887ad0aa619147bc850b27663c8c6c48f971f26031c215856f162e504403d4c6980de31a2a52c1c10639528e0a780ff0329528629c89e4a82320343bf880b0faa41b44f9941113b5527e29c8578a8232c84a08549d814602bc153549b81fe05440ca54999fc6171aa4bc5f50bba2802a2cc15128b13c7605e8f1ca9274bfc07086290b025244a4a8fff054e028c052844d0836064ca498196a92b09dc13e860aa92703a47e754918b0218a436f8663233a4612a45c27704854bfe36d83af25fe036c39e81d6a5ff4bfc36d83aea7674ecc4208b2b0bea27b2a41c29304594bfe2a6854f25fe37d239ec0b90e794ed61928a14a5ff03849da827b054e029ca2592ff1df203fc08d854d275f136428593aea77b04a470d52ff857e16042a78549059a0b8c0c78691062e4bfa9dac54d0a16457413b82a7014e252c0a7818509b2046c62753358b0218a4879c0470b493c7605582a6807700ec8794ef985720b3a6fac6290b02467442f4d9b83720d12675cef919d6088478e4c6986c600c2627cc691b5a313c0948d9a98d34c84634812f1be94c86091812519113de622f8f78a5ff1a2c314860b21fa19048cfc36f08453e1e17e82f9037a046a788c32b29053b5e1958b269c7f0a1410c4b258fe214aa4f0cec319f204a471e48b7958a0ccc54f489d8d264bfa070c0e10c52447242fc581292520f620c84468e13153c20d84468c8b2ef45c693b510810386070838f073a1534322804100d207ec4f080a5272a04243848fce8ea70404384c14f274903868cf80e10acb18fc8c240e1a33e1914314806903f616048c286410c86183c15c948b20d21b6c07082cf01fe060c0c4850b1296159493f8fcf03c202cc42f883d116a22742b38f108acb0e341b389e128960bcc26c93ae81c341a415c919f230a010416680e1074e02049fe84d924fe142c0f082b900d2157c9d2814b02fe02fc45b875281c30ae4901822f233e01041ba8361071a0d941b389e1277e513434c80a701ae04fc2b2850b03c2038426c80710e121d4e5c58f23138e2b341498a2a81c3078416882e909b238fc3a98ed701c2326c1138ed48ea73e1c5c58e3d09962c92384d3bd250e0cac38487530492)) (q (ReplayFast.packedGroup 6 0x248a473c0a70acd23761ee83d119b9234e037806d21f1231e29d91d0918b11ec2bc489b890e136c250401da44e0072424c62f1135007600e88489177122407e84a091733ecc800830e803b489c0368f21003922963ca840e82d305a45ef489b8a960e74a5c478780da3de43468f210f0d213e42788c70a622312427c5350a76239a00ed2250039212600e884f109217c447c484f909e007243ac62b0cc9007600e80b1005221d41e648978db622f243ac8512409216611282271b612146313910c907718c47e548378d121a342e148338c32477a411ce9d0252384a1a0c1251b810bae1f18e32803b0bac428801d06821a9405780a300d201b4a838303055e22e435f434190b2007435280b1015e028c037801500da009c153950706061afc45d81ff0db2086488783de803b00741a08889106d0d0600e88750dd2208c419883b015e02b41838333068221fc1668d9e90ff02b405181d08dd30b34a2f401d9112328c00e806f004e01ac374852d0d162e943c346e9803a02b405880a3015e48ec11288dd069201bc036806b0dd239247668ecb0a1e225c452833310fd1ba600e80ad0162028c057923b044a2374906806b06923794024806f00d2017c44d8e511c9e34bc6f18e4d08be0f8c06184cb04da1ba4a78489ba41a02bc0568349044a007405880a3247601bc44d8eed1bfe3bac28784cb11a5237605780ad069201b40358ecf1de2226c7294875803a02b405880a3015e48ec43a92430d7d21d605780a30dc20abc45d885890a321d44284323815e02b41914885891a144a43ac06d244e23f42ea85e7120a3c8448542eba44e0baa425c5ad19cd211e64285ad18f91d2e036806b22250c8e444834685d70c8c175874b11ee241481889030bce212a3a5c323120217542e788510d4a541c487432385d6211c3a580af004e087c056806d00d6323c63787870d1a4abc64a832311351e1e05880af00de01b4917474b8b5a2422175c0af015a01b4035874b05d61a2435392ae85d749dc43a90fb0e9602bc01382eb110a1e1a43ac74b015e02b4036806b10ea1a349579507122d21d63a580af004e172417585c90e9622148da89168f0f02c4057806f00da443c36c86bf10e91d2e2d3884700de01a402f806d00d6245c46e920d18e2328c6f287871856316c6358c6504da118c1af8c67009e03243a5478791ba318c9068c710b4e01a4036806b18e630e463c8ca5061a332c3c3872301ca05b41668c50999701bc676835f08ba0edc1ed8cf298e7132c4724c718b4e01bc0358ccb18e2328c6308c7319a1328e05880ad0acd31ce265850f23f1318e35180b1015e01bc03680270d7e1b64370910f25f5237635180af014601a400a806d004e0c0c35f86d90dc20abc82f48b98db2097a43ac87511f92226036806b21ad21d690b890a908f211c43a8916910b02bc056806d00d60b7c95748758d4621d435f86d9221921d618186a3015e009c10b85c90d1a02bc0138217192e01ac639806d194602b4012832102420d046318cc9061a21d2423c88911ba22142ea8847015a028c41d81d7039a3212442c8b9015e009c4248219192e0814181888491bb23f42ea8850917301b403780b1015e490c35f86d90dc2484a444c905111223dc42585ed080e22e2444c84b11ee02b401285e71206046c46e8cbb18c6045435c9507111146be27f91aea813121433e94092a65554e31785a4aaa318b48d154ef805a125473994ef0a492bce4bd853d1779253e4a7853d0a6e2bcaaa7d54d0472139241ec38b10795536018815b2739451e1c58419228d552e77c80432a1d5526197853d0fad4c0e30a9302a1bb11b486e4fbf9f7e166aaa3c5210ac1551630a91e4aa870794a7b55418d3e419aa9fc4fb170d54f62c3860aaa1f08f412081fe8ccf543c9628666a71f3b9c70f82d31e65451618c9145271d54ee19986c9064a3f42940c2f905fa06f4a40811aa327464c94050e78032439a175c2eb042d54e60fd82a8a97f11cca5f47f58fea167a958c41d256152960dd94a485ab081416a499193220a6c52154fb8a9a53eaa9bc04509694cfe99f8320aa6b1a7c91040c58c4e08f418f831b0d1a03d4062860e9e43161c79055338a9a12eaa98c63f06992ebe79485ad1db12e565d784dd172954be138820c9cc301940318e60a5bf119496f552d81860172a95c19f01a61c5aa94c3791c71368634b85410fad2f7e68b8da102d636b24fec9fd17be27e450185cf13fd476e8ed865e93fb54a44fe89f70bae27d24fec5d10bc627f2a94c5df0bd617c45e94bdf97be2f642ed8bd497bf17542f38bdeaa4f17b45ec523ba47602fa9dec2211aa9317e62f81352779549601483a8aa4700d403a513d83e2090a6f4c1b9062e44f263bc50d02bd315662a8c77025237a262ac13502563152a90c6190c2a28b2538c69f0d3a29c24bfc01712fd4a7e01680170c4a4a7a188c2b5062153be0dd815ca95b06fc08f4c43a9de52b4621539780ca018c698497f805a0ea217fcd0d19fe340468282ff1a0d0a8613182a092ab25fc0e689549d573aac9cb551f83d609fc10b551da72206c40c8551b88d20da41e65519801a00447d2494d839a071c4a65517aa2e2bfc0e3895aaa2f07340e289849fa709f484b8fd2a9db188ca76551588ce18f2a89c41d1ce55446073811caa1f0a1c10e550d89ea) (q (ReplayFast.packedGroup 6 0x4836682819904e2343413591751a0d481668282711a1a09840cc834704e634742368d1308e234441af84731a3209ac68382711a1a027c06f8307062e340428792730e561e64209508ba11649ca84ac19923b2425468551f98332046a8efc11b19fd410e0f18d049d9b0684766426f8b5609cc11282090e821dcc821402180560664767845b019e169c025802123be34140f58d071a360194137864f2451477e01091df00ca079468351df84e6012c22d80cf03b606643c4873b041e0b4c8e98d0c8043009c01081ab033a06a468c8d031a1a11bc8fa5101844253aa87dc2c301e64e4a40ac2890e1b06641a4463ba40234120cccc2903323454106c3f51a35066668a819908b234648808c28833330a440a8d030332018c68081b72225066668a80cf0c76083468281991a36089487d870ca3a31ea423f48159a2a033c31d820d1a0a06640d781b318523404686806304e2474438640cf819e30a231dcc290b4e2054688820d1a0a066405d91df0c760f1c8d283611a26343c033803723a21c428efc20d1a0a43ee13890fb1a1918ee31d88151a220834682819907fa346c6878225144e00dc68e8711239301940338d070c0a344a40ac20d1a0a205467f81bd1a1a09c468a81b11a06034c61483dd08ae477c2d791c91a39477e37291d1844a346a8e4cd15102a33fc0d88d0301a606dc680806303320834682804d037a343413881bf1a3230a41ee8ecd0c9a02ec05c85a70c95442e1e8910a902b20548e2cd03025230a240acd1508ae083468281af036a06cc6148d011a32343406784cb102943ee0d981bd21f5444e0948cfe944f08941398a26a21f161c30285c4a20306fc0da90fb99fe435e0948d029f4f0fd486b420d9f4e083282fcd9f1a19083682f8d1d041a30a282fccff0172078c10b94cd05a2344461481291a0606bc0da91c91a32417c86f50d788b21c4282fc71d0f1e078c10c94cd0b4e344468d846307c641fa7d3c0b91f4e342a31dcd1723b204d40d88d02841b346c6858ecb01720834682863b19fe3e9e1728fd4841b16ac11282730332083467f81b11a06032c82f8a26841b09cc0cc81291a0606bc0da81b31a023464686806305a6083439f8741019a1dcc7d38d088c7704a4681804b0c76033c68a507f89960ee231dc1b31a1a09d40da8d1908ce06bc6808063033202e405087170ede1dcc86b863b0b4e087490182d120fe341a86bc0b90c9a3f5c68486531a29433e0068d070776169c90150b385a2085a31ac055003a02fc8e7828504f6341c68286351a11417e1fa8d14a08709cc229863aa00311c41e6420b87c608942d6820a9fab085c015811c9f4b342c172905c9efb036c85942ed80a60bb4348836701e63ebc24c4e5388aa394a7bcc3cf07de0f1c1b08d0e9ee3169c68a811784fe341c03282791a120a1c68e804b04c2035422d865324510026004800b022d3bb67658d1c9dd704a4767c12119fd3b3622c8fd49d97116c68a4e819a0a413c6854e5386ba103a728c5ad1a35067e0cf82670f25393e032826d0f11393622b84591a2231f468c4e4986ce4712719c0a90156192a6ffc1b3254d3796067805c9bc7035432c84829bb30f746144dd385ca342a6d8c2772529367e16f8d0a9b23013438b8fa50f3200442094d4b80ca3df2697c7eb1a2933b606a827304420f7496f4ce788ae3452665c0d51a2918d62d582230e6e1d043b986510b56099431a4ca58ca216ac11182651946002c10492670e81328e132804d2451289e2d58c8f144d147604e8d15000e34446518ca50a3a3432652c1ad034a34642908d00994719442b18425090244043e587a68a3b34540038d1106d201540cc801d194634040d181a719fe346428e951b0236047c00b85872919328e2908d19035633fc3ff8d0a8b6b34542d38265191e0074145870d08ae116c22c8d111a3a346402a8c7d1a0603747ef8d0d025233fc0df85b51fc5323e000800b208531e603384550e1916d61df801d044616d42d3805518f20b44a9790470dee0174019811b01e6523263ec46f217531e6090926b01e244e23f5cd1b000f001c1138c28800f16a41ed82690ca6115c00383b70f1a1f2c31d40078ca609a42d48457000e1fac31d4007800e03541ed86fb00ba30a2639c199023d31c6021810c98df187430d8a3e970b13d427d8b8498d72c1c56083331535319e54b8b0506662afa632ca25141a0ccc50a4c639d4232040968df098b73ecc54b4c51825a04cc09a8d90948b29045224c418a9e111a61dd1e11ba530e661c8dd9085e345261cc437084e344a617c0cf219e2bf2616c471299a16fc01783cc97bf011c1d648a5884e2bf445287a295fb109ca854a2784e6089438649b78d4625be31f94fc92bf0c840dc831a92bb25744af8c2f044630b24afc225044e352a4aecd65277a30ea491d45515f924767409299191924663468603255d233e46781cd038e2462467c9b7038a247242cc8cf10b2314c1108db690b321641118c4089e7248c4b784f312bd248e27384dd12b9243e5408ab706662bb2485cab915120ccc578424f8c3e093a480c62125fd145e37086210dbe240435e86850d121994320866f0abe159c28b94a523de183a482cad3065a0c9449d49038d922ab20b9c173249d240631086e10abe21e428148fd8c36289a47cc1cd1ee215d247bc32b065a) (ReplayFast.packedGroup 6 0x12c04f802d05fe344c0a18d0505a611840cd878908aa3452230c45308de11c48fe8d190b8234720a1c1431a0203dc07a804d19fe06a4025802b0b7a118405e845308de11c410f91fd1a32347416885c18ee249c2230c1431a0203d407b85bd08c10bfe0a18d0101ee03d4016846905fe170468242ff88d208d60268cff0352027c01682d303361db419d419b8e7643443364143809a33fc0d48331045e037c09f8143028e143411a819b1a0a104417f423588de11a468c850f1a25066e04f804d19fe06a4025822f033647f43e5802d046a347423085a721fe346a230c02d079909ae168821a833700b4229819b046b16fc1e6419b88a6347423091cd1a25050e0268cff03520194025809f0e4e02840a1819b1a0908c68a58d1a8337114c01683cd0b7e3bb20a1c7290ee21d3c392873b03ba0b4c118820705264312026c02d009a347437392050286013468e82871a0a066c1418d0703ba027c13e8d0908223944104419b8286013468e82871a0a03bc68082891a1a0a0c683830d03ba027c921404d828608d4684827704f2341c682826b0e7201342d384130e6d01360a182351a1209e4682804d033603bc6808063013e09ac6cf907f0e1d09ae0778d01028608d4684827b1a1a09dc683830d04f234140ee809f247508d60a180bd01e603c401682351a0a09ac68885c18b7a0f32135c2351a0a332c614851d1a1603bc68080f101e6027c01582e504d6086a28ec2271a3510461118d1a86bb289c68d42359d96066c6658ca51a35066e0a180bd015203bc680801f004a069c0cd81a51a32340c6868fdf23ea0a1468e8c291a12341411a8d1119da345211ac1990c6a346a0a1c02d003e00940cc85c11a0a0d7405f80c10286347411a8d13082234443898d031efa342431b83c5079e147468d4637804a007c0cc835d017e1c4c68191d5028634747be8d090ca6116c06085c11a0a03bc68080630c6e328a389c1431a3a3b2c0778d01033618dc0a18d1d004a007c0cc835d017e03042e08d05009a018c04f87128c6f050c68e85c1224e3412208c1431a3a18dc012801f03320d7405f80c10b82341402680ef1a02018c04f85af08ca1044681819b0e271c543e5863c882303048ea8dd925be30a2179c7c90ab908d611a8d11028634742308637004a007c0cc835d017e03043898d0d0b8234140778d01013e037c01683cd0b4e31cc2b38d18846b050c68e85c11a0a16bc6c841438c6e009400f819906ba02fc06087131a1a1704682804d01de340403180f301e2027c01684111a26374c17991e10d22180c48c8d0705a2077481b87390e7641243ca8789046a050c40b42f383321c4c68682f30691374e0cc80ef01e203cc3898d0d0822344c2d391391b223442208c6010c0a10443484d918c6e009400f819906ba02fc06087131a1a170468280ef1a02027c22e8d910336340c8ea8dd90dca30a26c8c0630e7e0b448694c73809a018c0d3873f01420b44393908a902f161c91746378b823414209d2251a35104617992ae86bb41fc3898d0d06ba342c1708c7286bb114c05585c11a0a01340778d0100c6027c38a87170f961e6440b8d1d06ba11a468885af1a5e4214684435d81de3404031809f08a61704682804d0e2e1e6440b87131a1a344c68e845300c6027c02687170f321e2482a87150f9646141ae850f1a3211bc6888d150b5e0d7c31b83b708f2103a1aec453005a005c209841106be0d742128d111a1e0ea41fe90951851205e229847108e611b46888d19102e344a389c5c11a0a01340778d0100c6027c0d28dd320fe1c4c229847108e611b438b8d111a32344c3cc88178a1e205a389cdd320fe03bc68081a50b82341403180f301e2027c0cc87130b4e44e46888d1b244a499c68385670c0a346468984630a1e3642933c09f03ba0c3439b92438e7248ee8248234a44b089461447139ba641fc0778d010b82341401691e1244a1c4c6895225805a374c91290011a2241fc0778d0100c6027c0d285c11a0a01348f087170f320d7c0cc9137082548966e9907f01de3404031809f034a1704682804d005a478438b87991a324894689850f245f104c1af9204a44b3404389c04d0c0a1c4c6835205a00234428f0d00119ce34426e9cdd320ff033c68a4dd39a3a1b9c0778d0100c6027c0d285c11a0a01346cf87150f96374c68c907f224f16ac68d507f813e54526e9cd9f005a449c6888d0b295a170468285af009a03bc6808063013e069438a903f01e603c400b82d105d219b43488d071a5e34242c0950f23dd367e23284611a22546c68946e783321b9c353811e8dcf03cc07885870d2117066e991e08b7b16e42e0869084d716f468e84650b4e018c68d83e318e61b9a04fc261005609ac10b8d9f1a3a4814688826b013e037c0cc82d1058648942d386470b7a346c079849719fe15a468c90df0e3a1e3c83f83db1a2948961358261242f00ac10c4d9f84d60984015821704ea367c686520d805a4832902c26b240a417c135802d04ea3474906c5bf2001367e6cf826aa40b09ac13091e18056085a395d2731a2516f62db85bc84d734141388d0d240a09ac8408d1884d734141358d0704e634743028d1304e2343490683171a020c1c1328d09004a4814614801f23ea340c68a809f01be143c939872b0f32104c208835f23c234446f581351a2d))))) (q (q (q (ReplayFast.packedGroup 6 0x50c688804d19fe012c04f85af03be1e2482a873b041e00441db8dd91a29077e0048d1903be340400f80250332019c689846b0a423fcc05f421f801234640ef8d01033202f410f8067110e344a10fc21f1a120034682804d19fe012c04f87890e7609ac68e82831a0e104481b421f801a34140a18d11009a33fc025809f04fa09dc68e8d070b5e019481d866c801b002468c800d04fe341c032809f04f23424665804d19fe012c1428d0d03521c5c3cc821f017a06642b4421f83be34040a18d110a1a148496d8d12801b003468a81431a22013467f80df005630a41ee92170b4e0ee43c58feb042e0b44934905e801b34540048d1903be34040a18d11009a33fc04f802b022630a40948d03001a344c150881e81eb11cc85d400d88d6551a004c02b0012341411a8285216600246828235050a013467f81ab0286344426581df1a0203dc07a809f01be00ac86f871d0f1e41fc826806500ce00346838d130776169c10f860705e21a42150c5a7043108d668681431a22037c0268cff046a437c38e878f0e32002468281ab0996012c04f907f209a393c867423580123414168804d19fe06ac015821b1ee2085a004c04d19fe002416982351a1900260a18d11054234742d7804d19fe06ac265809f01be41fc004904c846b08d468481431a220a8468e85af06960664230c2d106910d2e0a18d11009a33fc06f827704f6341c68682d30b82437a150d1c920fe013467f81ab02863444265809f01be413416882d3102a343211ac235185109ae0a18d2f1a2108d6665804d19fe06ac0a18d110996027c1108e51229e54641dd41df84d6077c68e804d19fe007c012819904fa41fc11a81df1a3a013467f81a300c6050c688804b013e114c23684730e2e344c68c8d150f1e0a82135c1df1a3a013467f81a300c6050c688804b013e342466585bd0e2e1e3c135846d08e6344c68c8d1505430d7c2658dd9076909ae684804d19fe09ac682846105a6343416882a1027e00b400b801f004a0664266804d19fe077c68e8d0905421184168826b1a0a0b4c68690811a32332c0d1809f00c6012c2de870f0e46037c0cc834b0c0a0c1c39545bd809a33fc1358d0508c20b4c68682d11a120a840ef8d1d027e050c688802d002e007c012819908ba344c30284cd86964e549574461828634446738d091996077c68e804d19fe068c03181431a22027c06f8199209a132c68c835d88e6159a150cccb03be34741358d05009a33fc0a18d1105120a0c6868d0705a6339c1ae41df8286344423081df04d634140268cff04f63434169907f0541077e83f81de88c334bc68441df809a33fc1358d0505420b4c68681df0e190a860a18d1108ca013467f81a3013e018c02587170f1e1c5481f826b1a0a16bc39f820f00220edc02d8c2883bf050c688846504d634142d7804d027e33fc0d180630096027c06f8be717d20b4416180f9090a41fc38a8717209a1cfc81f878f099a34bc107801103be0edc3a18d1500b60f6c116426b80560a841358ccb25463422135c13f0542118401585bd04fe0a1413c8d071a1a3424135835c8b7b0a8490b446182863444026801f004a00ac0cc845308ca118c68e8d19050e087c05f82c301f2125c7f9435d809a33fc03181a301be027c025870f0e46445418681670672075468142a182863444673804d028604fc150828720fe16dc67f81a300c63444025809f01be00b400b801f004a00ac0cc80a11fd6118486f8d1908e615a424b948d042d0a86a5888370b861a2c07c419b81ea03dc2de41438336013467f8111009a33fc0cd81431a0a0b4c6868c290c6e0d742d382d1013e06641a4827b050234246838ccb0442352a0a1cc290c6e0d740cd82d1009a33fc025802b0b7e4194a8f82171a3a346c6848d07050a194466582271a1a06a40a191fd06661d7415047139a2a116468c463783360b440268cff1a2a116c22c8d1d1a3218dc68282d325c234321aec02d079a066c168804d19fe00b401580bd08a611bc238821f1a32345468e8d050356033c1e483cf06ba30a20cdc04d19fe012c04f80df005a066c229846f08d211c468c8d131a2a34740d58067019e1c5c82687a90982345c38983c9079e0ff46878d1b0c9e2bf2389c19b08de34640268cff08a606ac68a80cf013e11a4689806700961c543e584711a3a169c8558d1a833700b40cd83c48dcf08c4687463788b6483468e46358442440400282068337013467f819b035634640cc85668337066c68683cf009a33fc04f802d003e00941e68c290b4e47640948deb1a06342c6878d151a3647d401b80cf1c9a342417f8659044e341438885bf05be19a4445419b879e013467f809f005a06a41e685a7185247640948deb1a06343c68a8d1b1c9a00dc067819b05fe34246828659044e16fc388866910990bfe1128c8f0e7d066e0268cff0096027c01682ff04f209ec13b8d051a1a341c0d48065033641fc3c445c18e3619b217fc04d19fe007c0128199046b170405f4143809a33fc01281990286342411a8d0505fe42742e0c0db2389118601590b285ff050c68482351a0a09e40268cff03520194025809f0056114c237847101421c5468c8d1d0ede1f2c93882d10c7a169c10f4235809a33fc0d480650096027c169823508a611bc23880a11a3234743b792708287013467f81a900ca) (ReplayFast.packedGroup 6 0x1cec81f878f009a01940338d072a86344a026cc29000e004467f81291a06475404e8d0f23b20304024878924de044c68c92d31a220f7487081dc800b104c003801119fe30a40948d0323aa002c37b809d1a1e011c00287a101b634248ec80c10412081c2d38111022a013468d8d11194a196410683fd24fe3472002cc29013a343c00380a5014600240ed8005006207741b08d1080170004614801119fe104c00380c10092411c00587930222068c81b8d011a0e0c5c875400b80ca018c0058d071a0241141034001802233fc0038c29033a000461480590442410c0674059800e03046148049002233fc68681a9022e1e2439d87930dee0004055809f1a1e066468282d30e7e18d468a85a700b2077486c8d108333000400380a92595045e0008d0d002233fc00380a9014a002403280670016341c68981e529ee343c067809f0dee411c08b92cb1a09045e1698206819f001c0548c290442085c682409f800e30a40048199013a475406740019a1a0004682809f022e343c00480651a0e07ac0338d13000e0294a7b4117802233fc0038c29022e0676684814381b6435a08bc09f00ce344c0328d07002233fc0038c29022e475486b41178516001c06080ab18520fa406e8d0b05b60b9c08b86fd0dfe1d743d48d1b044e1964240829f084a09140ea8fc327fa181c8cf8690822f08c4614409f802233fc0d48007018230a402487930dee027c08b86e71a11045e00380a50146002468582db05ce03d60f18e48813f001c07a8c2880030b440088cff1a1a06a400380c1015630a48ec81291a06475406d8d090442027c6878deb1a220f7408b8001001644a4880409f806e02741f487110dee002c8238206809b001c0608c29009234541ee90e300020772003c0070332004467f819d03ae340a010c3610789001e68a804d0286344402a8021000e34141328c290442332c0048199041e341c04f8d0f006e0fa404e87110dee019c00590471a26081c23482d1239e082a04fc20f1a0e01b402681431a22015401080071a0a09946148221199601240cc8361013e1e240338d1308d202fc1418d1d046a169c64783cf1fc508d60038d05224e241a04fc1431a22027c1e2809f1a2a01340a18d110042001c6828ccb08e211a468e8d130ca6019c1e485a71945083e68a804d0286344401080071a0a09946148221199601240328d4b23fa1e242d387cb0df602746878361013e49fc82c8d1c813f30a401080071a0a088468a86fb013a343c0a18d11079e0ff404f409d806e0fa46f2404d985200448ec8713028634449698d0f1a2a30a404e81431a2200840038d0508aa0fa4689804d2a35044616880090332044476741138012066408991de8287345401080071a0a0994614822119960f7422b8e510dc9045e02487890e22438c39d8005022a081a003c007050e34740108d150ca6116c13f8d0700ca0a146868261015e014c6658c29001206640f182350fd6344468d820f1a32050c2d38215024233fc0d48116841f30a40248009035a3e9c3c980330f42083a11acc290a3a008210fc2c91c91001e68a80530332346c00e80bf23f630a468d83f500421964113828b000e34442df83c10cd22732003c021000e191c68e40219a12008468d420b9a1a0b4c76741df806e0fa461741dd87ba3792067ceeb1a05008601085a70c76008400e81990b5616b468e8d1104fa4322010c02100a233fc6148199043d008661481990042089411a40218416347400e8c29033209ac0108d050b8e09cc0ee90a3017e341c83f827b00ca1cdc686873b019e004467f81a905a63b2c17f40cf98520fbc1fb8d0f1a2e4b4c7658ebb1a310086135820b1a3a00740cc909d0042344441b8d1518520f8c00e800920ba078c3538e491a1e077c01b878f0dfe3792010c453001211bc1e183c11a2a346406780331fd2084c01040cf985234541fa864f019e379437e86ff0fce1ea42fb84830d5615ac2848d1684d709ac31d41ed83da0862135c20b1a3a30a40cc827303ba428c683907f0e6e411c37b826f1a221194135426f98523de4614805d006e004468791d906c20ff41e341dd84e630a4229907f04d6344423784691a2a3464689864f07ea31e413781a7035a07746808d0d1a0e0c5c8f7426b87c61b92105c01d033209f405f81991a2a30a42368d1308e23444849878d207e415403384731a32114c067827d041608d66828fa519fe087e95390d6841730a40cc8ebb04161184686420f806208361b083691a1e344c1f38afc83bf115c1e890cc8287066423781df04f2050c93041df88de34241e681df1a2e0fcc067802f06b20d841b48d0f1a261154a388d1d0ca622920efc46f25a6083468783cd2a3600dc0148d131a36077c68482270cb230ba0efc199213a050e96280f581b6340c68582e52225027e132800903321bec39d863523b20b44090404d8442099466585a718f2344c2da8d1a802300248fc400d834247da004c1431a22339c83f81431a22013467f800d1a0a002468c801f004a00440ce8d0301ea30a468e809f1a2a33b4684927b23e5027e05e90ba8023050c688809f1a1a004413d82891a1234bc68e401180220b4404f870d1a1900460a18d11001a0044682409f828634440268cff001a34141698011802234748e48e51013e003468284130e7d004610f800d1a0a)) (q (ReplayFast.packedGroup 6 0x108a6cbcc47025a365a823c12b1879411630b861516d9410e1178f2082db19241a6400382da000a806d00d12b540fe29e925ca0770ccc844503797ca281c14d8b0ca04f0ccc188501d92e214f45c6500d866624e27f7cdaf187e089c6d24ebf9b5e3a6ea6c8df89d273a6c74986511d7d3a6e32c864f1d353fae5cd8539179d0b0e34682c3278d09c6303869084db09c41368ec892c3251c0e6896082bb05742954fb98d3e2a227d3c6a1153d323e30c93c49177186c64745dd8a6622ea2ecc5d90bb93e9629c935491bb0f6c46e4f91883253ba7bcc45b21593dc63109326800706940014f0784423e4243dc45d10f53bb62138e5288af115c8854eeb8c62403a767c25720393b2e2a594329d77152c8d74e81806a54b2728c62b266d393e2a2916a8f1b05f43c64e4d8c464472715c6212a6106de030939682cb06dc0b24029805247aa70cc04f225d376616194809ba71884a2e4dc3865650126cfc69322c9364630f93dc9a970cac9b745b18d3a16c26a2c6a30b890ce606883389a5f049c990443b8a7610ea20ac5470829260e16089829a3b17a498b4d1b8ad63cb268cc6090c1e11c496a445f88be109c2b792ab287e207268bc2472a4534560d692289a2714ec1be84ed23251f0e27d92f1205910b640d934f0f8610b42884d118fb61a4c29d925b0c3619e43eb4d0f890a1a2c9fb849e9a1b4bdc35948c58a762312685c62d226534261998cca8b6717b435083b30afa08142d94d078c620c6498d93949a0b416c92243fbaa520de41fd4d038d464be49468d01850e4b2a44dc4870d3a13b429c86b126ea200c40087ad0f6e226c09184d099ff01fc06e4ced881243642034ce7a58e4d4c8364cd7839a13bc4514ccb856a4032652c69722ed328e8ee86ae991f14fc9a64c79865e18643fd4c73865a530a631c48f26c6439262fc6192761208e4118cb6985f3a9c7108129198930a619780730a863ee41284be98a92054c9df4b1d8d2a1a5c58e4be78b0201ec5e3c39324792dfe307860916f30a0c3254b1996324fbc58d84e716f10b6608a82d8967b3a0c6fe812919250a16a8f915d06420a140dc8348964f0a6c7894afd89224eca528c6251f951ff636482b50ff9289e0ee868b2a2527d6025804902752766270924493832d1c48ccb3309c22ca2452cf8f21f122862f285e3168d222e15b86908cc3198c33086de910f1a3416182c124a248f243ac32f0652284a0b1c697178d05760ae816303761492426ccd90856335a40acd251c5507ce40a81f313b1205e89883c486ef02a488c41f383e620541bb89c8902b27040f947f1883a1cac7fd8dd70d1a010488347eb86662b4a216c427085a3fba3f3c043007e06523e5c7fb0cf2165a3e4c2b7116a50e23ccc32922fe409a3c7c0e902bd1e3607481af02bd1e2e15e811c8edf44c41e4476d93a217ac59d475d83f6292a3a1c2970e830a4c502473fa1da1afa39dc497092a3f3a39cd51703aa3a8239bd4750d211ca639485cf0bb22722394c9cb0bca27d22eec5d30bc227da008c01125821ca42f485dd17a51ca6960872917b11cae31288a08e53164496094468e3b09cc2f493708e3700bc121828325511c662c781dc8e271b2419491528e1b152ca0346fd8c4254c4790856325111bde31f94e88dcf190c88446e586fa38e2336c39f11b518ee33c8fc08c6f189431f88750c6b1b6c22845f78cea19c42a091768b831acc09b871f101516f62f5861d0526166462487e30efe1d248368135045916d67998f07061a39ba2b4c69d173d14769f6865c88c34a3c23084f509f62de2266c4f52a7d128e2aa91fe88c34a3c5d38453a51e13bc5bf44139c32370c0928cbc882315545da43c3857e52421e0d4710c150eee05c821881eb014c07a43b998be318a1acc2bf04690d2e31994ec85cf188c120925122390a8626d826e853f1a1c084953306ea167a13fc54d275109e6857818e84df121c1be853f093d08c6118826f175213a43538a910d321ac44018801101620343d687b70e3e1dfc13c81fb14a62bfc4f9832b20da2c9c0e1833325422af213cc0fb02122e3408a84871136351409c84a30c8a0f5c9838b32846b45ec11a944c84df2ea427486a715223ecc5e4826f171a08c45d484e90d32200c13c8bcf0c2a09fc8f2427997522e342438279179209fe1ba837d1ff62d9213cc7ad171a127c322862b083a54c2137c231175204245288fb710061f6c13c861b04de2d9213cc687021254cc1ba94350b3d08d6a5287f084632ea4274823110061eb411a86a30d120b3c353830484e717a42cf426f8d0e54cc351826b87221422132c32b26b108d65de80fb0212506490f8b8c84633edc5d4420f802e03fc9df420d8c4e08f4307420b85c60d22104d2570716081e018858f0482077620e9120833b22248a381f903ea00c20ccc0311f5e0e2ca994143814a40aca7b844c822f1b6c36c844682271b1c34b93d4822318c4a3340cf88b206b43c9409f81d253ca04ec6db032d01660dc948e809b034c8924011a3ce2cf495d8b428017192c236860e8013105c003c625069900060088cff1852000486b400584a60aa2000c00701b6342400082671a1a09947404001802233fc0038c290286000468a80071c9a0372000c0011d02104c0088cff000e029461480090252340c8ea800b0dee027468780050e82) (q (ReplayFast.packedGroup 6 0x1f443d6849f204f0dd472650138fde07043638b2b1206244c2a3841d0c4a308c18b852b0ace1a1c23987f09847189420e81dd0c1a161c88147ef96662d143638b2b12063e3c58b847b184e1fbc2a292b51c9e4c94603c15916523f8c08d8c230996301a3f7c9030d8e2cac7c787b196662d14591891309de16045918b1708f61b1c59589030d9a19ec36590130a9225947268375093e1ec43ce87ef087e102c039820d1465404e2c086230d8e2cac8ce918b0a493e3e8c092b10d163e3a489cb3b16462ccc5a28b17074a244a610cb3b16462c5c1d2837d1841367e36686cb0d9e404c3bf8d9e979b004c9b1848f02a604245e6951317d13f9e1ae872a967f152459f4fc99b462d1a39dc0130e75368e36686cf2a092cfe00981531b4645ec0828b3e922711ec4894f8f8a8e10740ee8de90a513c162ef93ea9d3709046ddc0131c6a53e40184da38572054c95887e7230e4efa103c0130752544c0ad82068e6b1b2c33c87350ba2497a6cac6911983004c7c748f383f223ca28ec29b0a393206372930904dd30ce1be8ac8869708bc1a54c1f8e522732489c37d183d23ee310866a91e7004c96c917b047238d2470d493032d23663638fc891670b7ca8f46f387161bca0b0c31702c1115e26584569163004c0829476915f084ca20484d909a30ca1bfc35b06fd22a6338867b241d21562438ca490633d0477185af1ea120b630d8d129053531440145cb84423812153cc81198215bc65e40b78c4e182a05ac94b10bd02ce1668c4e814b1f7439840558baa3652029c4dd1f41014614d9302804715148c7401fa81636ea009c0b5014a004c15380528027004c02980b3254e409c0fd801f22123c1414588a9004620b447d832d20f61a7446c402380a6215405992a7204e44246d180230bd6244a011c0511d35004e028805301663f9c953902722123c1462788f30c5a02dc2e586e10d7220c4009887922b622c42aa88b2802720c4029885501663f9c953902722121b840fd801f1b46015401180131052100c1d68eeb11c1007e05a805301663f9c9539109014a36c405b90690c5a007c457818f2a020d1418193d0a2130b3405b48afa04e02d402980b31fce4a9c316805500a2008c0098f05237607ec6279069013a44cc1d684030a1520a62e5882901fa22ba813c8a9039a23ca7f3c0b5014a0abc029c855115202cc052805311e6075c0e6891c9f0314342114f5f8122063a782c05118a23a7e62b8127187d389e0848ff89be3189c36f4d138d8e5322622cf5f1c4d27e630a86d70cf2167246fc61b1a25235630d857d1fcd2236192902690fb1414750482b8a0a1002413c2b9286d02de05b88d500a20ee44468504816f02cc05281d7111a22a405b80b300a2311474f810911e607346f8882711be132c2b38842904f014447981cd1be20ee426a8e9f00a62cf405b8f05104e0bdc94883310d321ac4840880d10861dfc2658351065a20aa413c9f90d62202c3ea887d104e132c8164f05822a0b4c415832d25d5338608492392a65223678288a9016a02cc052805300a20d24479888d03ae073459e882305a637c2645c72b0d1646025eacf5f1c492f360a98b3f230e2f34a264b3f8d1e338471a4b39808a4f2a4ffc23d230e0c7c34682bf038241448b343198d220c6489e49f98d3a1a7c43e49cf864e0ca449645d38ba6273c5ea85ed167d273e2f085d51671174e4e789f90ba627fa46ec8dd19ea322c7c048378d1a1a2434785c927e220da7c4c047228123767c488dd19c944061c99552a1ff0e5c27f86bd0db21b6c8d650ed8cce081464f4fa38baa3e8a7fcc54d09793f16342868709fe3fe216ac6171f8907be19982d503de3e927cdc42b100d3b167528b439c3e04a46614a039406510c95f8b370bea27da501cec51686549c5014ec5a57a4afc2f389ce8ae33b142b88f9aa1c73934a8743c38a420f0c18d834496cf15bc5b34b278be22c9a870ca5f21bf0a4c585506b85260a6c52e4fb98d3a3ee203cc455085611fc8358078a1af1aac23050d19f5e12ea7afcf5f099613047ae4f5f9ebe130c7b45057809e119482b4e15897e3852089c3290225433e3488e35892e12540184d2586de22d20cdc3bf033600c240acd25102a349c21b8e34a19b136c27689e69333280c4cc82971379120e22d865309050ab606d82aca19316040b68b7ea18b12b47ee50b7841a11b48b34bcd88424e525d9c6c915892e665c48bcd1766135c5cc48e78156239a657ccaf196a194c67a4caf8c9e194465750b3a8e633ea857c3fd234942b6313858f0476182a1a0c341196d418e11e90b69fdb1a4c83140f9892e03e222bc4571fda44fa854c06d25ad421e031908696cf1154069800d21512c5658a8b4f06f62d9a806d00d128942ae2aa8b28a13b427475e856b171542762b68b8a802300447a750959eae53d4773509386864e548d5508b995652ca842c18f250605926adc06504c61e2243dc06500c2356a408c87b102253c26efcddf0a7a45fa83fc53f06fa4cb43724e23897e130471150658d121a342e24b6b889a4a5c2234a3d947a2dac30f8a56947b187430d8a3c9c5b186c716500b883a001a3ccc1c709de402a089c48902821b2408991770ada1e623b1c3330ec6409a82fc47b0cbd416e1c98e4ca0b30054a924fa58d36177c3574ddd8bd237747d2504d88da) (ReplayFast.packedGroup 6 0x124c47048118a1e2042426c84d186e109c21b8c3491c323840ca50b98a123fe285ac54d011606540a7913503f207d40cc501b82123be2665c333039a406c66550a9a1264e42851d2852a3942868de951ca1170424845509383724e8a845c68f283941a681c815e9f474b1c14987e30e923e8a009c01321a1408e00990a88337004c0cd50138026433a71ac0131c69403e009908a9fbf004c8494d1980263462161c01305852bf60098afc9a0f004c68348a580262292173c01305cd221e00988869f9f004c959473780261cda3e4c0130f911b9e00986e6833b004c0ce4e498026392210fc013043d3f2600994f68333004c0cc4faf8026553a74dc013291938e6009916e9b47004ca7d44e5802613926cfc013297d341600994108ea7004c3a94c69802631a2655c01322452bae0098aea984f004ca3a4c25802632aa610c01327293036009939c97fb004c85a4bf9802649425fbc01324b12fd600990a28053004c0144bf3802647d25f8c01321412fb6009914c97d7004c7ef4ba580263f3a05fc013017d00c600980309463004c7d749cb80262e92489c1c92331240e0e48e8691fb0cb40e2835691ef4a1417d48df9982459a460c3051df122ee2aa8d04914723dc4a3832f142d1fc630e86151461014e3f087b300a51fbe30e88fc8fd3482c33a91528fa718ac80747358a7e0df446f86730cea48d471c46cd86ea2202062c4f5018918e62058e2a8b9b022ca31819508164e1a2b2c5870b99119681193f927ad0c6634f8fec840f022c0ca4179839a422206fc5eb0ba2272a062c8bb25f9029600986c71206230459580a5018a0c64103848f0a8a05e406f815b08ca10849ca803104820c6c05280c512061b1c59580df11820c6410385450c42054c4b28ad30662468c59989c11b3e2d1a232c01302b61514310848f02f243f412094af0061037e0098903014a03143638b2b11820c641038545091e05e42958421272a0c8400986c71656240c46080a5018a0c641038545091e14ac20f842102f20f1495a89ff14662c5c32686c90482181439a94110062259499c80df00e62fb45fe8bf317ea119413a8639034a1fa439181468633004c2c0841d2242090418c8e350742393218cc013083a160489082410f623fec1d0838d2a99081e06286c716560c643638b2b040e15244b28b17018a160405289030d9a146c87e8565041a08fc18b8a33267201cc5f987ef26b6087453991bd0fa51fbe26c850b17f11f4e5f582d317e11b360628581014a18848ce86c7165603140528903230a14b432090811295081e06286c71656081c18cc495092e3032103c903018a2c5c3638b2b040e056c61289030d8e2cac0a98965027e0294062862115a62c8c2c086cd0a4a08342a98a3323462ccc26c81c91a9646c44514207814a031431085810d8e2cac8ce852a818b1b1c59588c112060c6424780c51ff60e2c1cf8206818b240c3f787f122ba004c18c86c71656031421089030fde056c460824126c600c2062c9030d8e2cac3f781530fe20c6472780c5146602947158b410aa6259409f8b170a8a1884569848f16761b34338867923462ccc5a381c91a96174439887d30fba13548be8e388fe3240c3638b2b014a0c642a2862115a62cec3678331062e468c7908b33168e2d042e892648fdf240c4a586c716560c6439ad2b50a8a123c295841f21010c6605286c716560c6420e8e2b1682151c59d86211ff60dd48d18b4709b21cd23d8c0132a26056c8c0841d0c420c5c452860d1fbe01f46eb45bb847a4ddc106431996462ca459984d70a063082052c01312061b1c59587ef0f62123c2a280a502f223043f88319084214849ce43198026123c2a2858102f20c6487e91850a56090411f914508e6056c018864b0b760e3c1b943198026054c90c8421273908261628241063505e61d1935e814b1b1c59587b1091e1fbc4608903167605e420e91812a26486409f815b018a25941048071014a0c64660803d0cd908260098209073e495a0bccb45162e2ccc23d817912262c5c3638b2b0f62151424787ef120603144b28a3300e62fdc603c093249a00f425d49138d8e2cac3f78827120505e658b8b45166611ec3638b2b0f6215142478903264a149495a8c07184d02965a288a10d8e2cac3d88545091e1b3436586790d9e3f2426a9197096a03ec1ba8179014a165a3f8c6c716561ec42a287ef1182240c992915d26c63a6a3d8c0130d8e2cac46089030fe216043d8841d224209047fd83a1071a38d4018815b2a251ec63f88b330fde2d144818b1708f61ec448980c512ca28cc039933917ed244e2c086230d8e2cac481919d20d11fc63f786c71656240c48990130fe2147c4a547f192061b1c5958913168a2cec8098da30fde107483480c506321a14a89862522ba45143f84319aa261074890872b047e0c6423986a30c9541a6a73944c9b472d1c26c8da2a02718943638b2b083a151c4608903264a46043459121048236ec7fd80411bad3f9ea4a93a0984b1084606c01311823f3a3f7c6c71656240c3f78c25091e3034611cc23062e544a606cc250fde07045998b45162e11ec59986c71656240c2b3841f2432259485c81c7181930963f781c10d8e2cac80985811fce2c8c5998b45162e11ec83484ef184941a65998b45162e404c59187ef0aa61b3433d84d525a2)))) (q (q (ReplayFast.packedGroup 6 0xf56318911685d70bac1ea8c4d19a9343ea3d8cbd07c63cfa675c0e9235530b61978a1e97130c146554b878cf6127a508c5410a7226124aece3502ae39ca45dc32506562842459c8b91609221e7e785c48eb316846a5438d871a554a39cc0eb02191136041844c8baf00fc02181968b470e74aa944319c6a1492176c4931749066e05c80a70555024e0cd809305da17c42ef8be085db28042eb8a048337066c2d181470d56066c04985a30a0a1d6400e82ed07360e2461293070afe1a9c34984071d36221c940862303f62e9439d82cd01e61b8c15493490ac61b7c87e8551045e313c0e1818d0e7222cc2f8895d19d64384a278a5f16ea10c460d91189167266c4f689db140a0cac14b8fbc910f1a9c0cd857f0b460bb41cd801d0712309410990130d5614142038c2d260e158c8c24759971217c486688b28e732bc457a88bb15fd168e0cd801d056e168c0fb81fd14624eda2d1c2b727321aac284819b0afe1a9c049801d03ee07f480993b705da168c1b38e49225a03cc3718fcb0eb10bb6726819a82d3042c25d415589da136c5aa409383360bb40498147872e3932049d1e10d56066c176905b003a2e1c72681fd03f607dc1c48bf90a0a024c45891eb23e6063c0a79085189d024e355819b05da478400e85810a0a07dc7268bf903f607f45c3905b110e0754049814701e6451434882e91d42233c2ef8954828f066c0fe81fb0d560bb482d809323c2075400e85810a0a515c0fb8e4d17f20e245c381470e7205548fa8ef9201e1ac407b880302d21eb4687897082ab1ce40cd81fb0d560bb48f086290b0207dc1e0801d0a0a39345fc8887060252c48fa8155239d1ce635591e10a0a2e1c1668738a39f007467684070156473a8fac85f2a36101a1e0d203078147ce04880ab19d947ae93d8ceca28b4a148a251c592420cb44df49df8c8205120a3c9df028e14e429d85df13a5277e4ef91c50a7e177c5b051e7a00219925c3c4cd0bbe433427d89df970e177c4ef51e58d922ada8f0c19b05da416c00e88870c524954353857f073607dc80986fca3bf07144aa4fdd839251b26a5c4a90d211c8e997825e85db0bb439149298aaa2f2a20ac4150acd1c8ea4b948685db066c314801d0d4e4db42bf80470e461aac0cd862900f64db417693990a12011c35383a723160d8494693b705b61ce2176c6ab03364db4023857f0d4e01ec00e839d071a140426c938b184a084c80993b705da1d660ea8fdc8e4752bc9c5821323251c4e195832d125105ee50f8327154d051e29c853b169d038e27d86b1101a1dfc40587d510061cbc40281cd0d2614f4196902d0af241ec1a8845901aa06b4133875921221c3c30f80731a961c8c3898d1302f6038c0a351dd870e2baa8ecc61b29c5475630e87faa39f546c68c4b019602177c4dc51cd805e006c0ff419b8336472668e89fb0bbe2f5a68ec5d1166b17ac50040df9a3a037c68e8b351391471629c853f13ad46c6310863f0cc946be5f586688edb12ec2a2855e8337066c3b6913d235e18ac2a5839108a23b3c79051af8d4e066c15b8587235a1bf489e51ad891e1a428c9ca311d35463e1cc84089167277427089de83371aac282913d0eda464c0cd88b3227a19a48f78f208337066c459cc2d080d066e8c78213056e1a9c00e85c31e42552c459831d0336007400c80171c9210228c9d13d0d4e25ba8c7c5b9080d3f767ee8c4ea2ff0cf419f80be8053006c014517da50a252a841c2b705c2420c08d4bfda2d62ff28bdc68b0b12453625b810b821645328bbc567037614aa8b8c5471bae149403e8e3491ef0afc47b831c8edb1db42fa85e913f545be45881968bef0cb42fb4175865a07140ba516baa6e12da8b3c4e909f62ea22fbc0fd0bed459629888baa27b44f42f185eb14092ca63648b28a29f15343478c25073245c2614c61f185145360818030a297084ca5440f982a203e280ac5871d35231e08080308caf185c46346558caa195c80a51479c6a1f228a2c0e702d1450607382fca27b2f6c2f889faa273072445d4faf865a3682538c0e902192286210820c907b1f6c8f443198662457a0e0c7fd1112070453980a516762d144b288a115a618541968a710632203429785430a8214dc3bf8b1716462cac9b181c52a823cdc1988a331f5e18c441e508b857207e48c3814f11bd0706539869f0ffa2cec5a288a1038215345a281092a8a0dd484584ba83831a7c5918a711012200c5698889057244e45958153104e46ac0e08b3ea2731f6c30a80a50a663fb41958a3303f244e4045913d0c66153ca5188dea27b1bbc981828b20c544e658b913586fa167a479c1530572209c47981c123551ff616b8b468b27164c3fe4b29864e4d6248cc4210c110b5e3f58a73155a246415a82d7022a2ca2897c08b0a9e064a894c6e31f952cdea8f94988b9b153c2e648a1967622845a24a7194e21aba3f8c7f12a422cda550c6470c9202fa3f5d12714ca449c3f58aa0869b191c93c84690699449e556833314e538967128ccf02523ab2892c61d2681448e0238a30a23f15348d348bb89c222ea59ac5df16691eee3dd8514a23b0cc493251198656454a88ac57b045e0772684d11f1a11444e51884b6a21712ec884c4930922440e0fc90d183ea00c2867c97f1c91115e7a28d6f1ea63d2c70f84571e7930de2a69197096e) (ReplayFast.packedGroup 6 0x152424a84210a553c260e68b04942702f4989449d94260c9451141639032058c90587df09392c4e2c6871b8e362da22fccabd15fe0ccc54845899982180c2fc80af1e110dce2c48372945b2e6c30c8a46925b0cb449647ef8fde2c4c30f8a2ca3ff1894890928d0c111b0636d86c0a24747fc7975075865e0cac4ac4b598a7a2d6282cc6a30a110a7634a829c82bb00b42a2842102b93fa62c18547244600c27cbd075177d3dd6121800a8c2311c423486109e1316347b98fe90c952da620d912088d711ac3064b25964a149a202c3bf06ce101252ac6c9157d28e652a86190c2e185451c4a559e12295430f8b689e13186c30e8a3a97b3186430e8bd89cfb4eb43584dd197a22f142aa8bb69b3b15545ab4cf583ea07e486643418682384a58dcb11163533c634a9236939f0af40904875939e21d44a14cef856e1ce40ec927299bb0c740c291a699b337849178cf8987b469493f860c98770cbc039948887ef143c67743ef9d7e0fae09781291b390f961f283ef07ee0fac1f88cd8985716043118d1880073c8c73e8f091ed637840018d8882e3315c61e8171185530e60a28b7e87db30e461d8dd087cb0fbc66e83ed07ca33d266eccdd07e63dd24f8c6210cdd13f601683aa89f313f427c89f099b74a641d2905921ce042489184b687df336c1f783e707d233e21f7ccf107de3e5a94cc54d0a9e0e9294bc07b07493bfe1128efea51f53646364b378c7e38ac59b8f20a3e302ac5b545658c7e15927a3d28505ed3cee7f191f123092e9e9478c9293832e9c4e04c27984e3cea650c923197227425d3d399174d0f5e771812d1bf90f4e1e983d6992f325c2d585ad1e8d325e76e85a91dd1212e4258c970b523282948d2b91ee54a3e76e83dd1dc1002e005860aa2fb43548be528d8506090a7b9c60b0c1a01bc6604cdb9eee3dcc1fa8cda9b6b01141d5401f9b6a088400f4db59b6a0494700528b84ae0c82943c2251d0604a46fe484b8b56212a70ecf311c3a0b4c7725283a85e0eaa93cc02d00360432855c8890572404a79cd1311fd2205a089c6970225237659590ab16650bae17588dc9a971a2c3438d4a995f32bc67e4cb99e7249e41fa83e7197149e666183e91e792e9e27c84e7174d343e6878cc31e960f747a2441188222f3a79dc10b059d0f5e1eb8f3aa4ef045454d43fb88f20fea208c41117850766167804303b149ce2dc82fca4e34a2c7fe43d7997e0f5c7a04f399e9632f41f78f38a4d7173c2be907e92eb14ec29a854312e925a629b853512d149a615f858318493f3e8e18fcf1d3509ae8cb826b00452b9656c837d15c94856a8d84468c771abc40188050fb618ea8f5c06d00d24852365c4870d9517366fb884101f617328a1d14323d530ce1bc8c329fbf095c2244bb99a0a3f7c0184b4b86661dd2427d21d109d25f65dc853712f92d265a584e11691499e13d8722a4c30c844af878ea4bf0e345d24f8999c23e2292ec1d51d49496e0e2895699c33384915838f195549662a7808b03f2528c440811103ea31a2902c05b198547861c78c269fbf053c8498fdea31b40d4a8f915ca2db220463481109f1304247c48ce0915303f42a088a91b41431623e8a3686ef0ddc5f64f5f9bc233e40978ec29303047c8de9511014e06c47af4967a40a259a4abc957039a26024a9c953038a4c5457b41c18d560702845c889211542d608490b499970c946654b3f9a522cfa39ad22b1799174e276873481bf037c2e9448381aa120a0f7c69b03dd3e9e34e8fa69a2f030c68b419f8ce2067a229c4fb08a52bf69158afc9f2348ac8f042eda4560bb2457c58b115d05860dc81609d9715248c64b9586ca43122c1c5471f210e362c1838c8f97124476546cb8a7245b231dc6950f95050e040814286a714f41a9419d8a8e0672173c06d05cd067e365863a81a303440cf404d83420132266c4cd172913969cd84e4a4a35444850495392a607344be4d159e7a3d141e88f4a954b5444a60811c941f283c50d83271549283e1958325141d252668a8949065e286268ac32b065a2492551cd1512b60cbc512493d927a2a8c1948948a4870c9455b493d865a0c9449e4b5b930e0cb45824373a88a0dca4a8cb5b12a148ee633861d18c948e61668012a45f049471e5229859a4dcc2cf5225972214e45e44af395e614c429b898492ef14c429e89768cdb1a3c76582bb021619b46134bf5896a12f4248810a954f2fd418d45cd86ea17324a0d22512820cb455343b18af60ec49a55225864a0ca44a945f78d2617dca864ba189f62e8257ec10915fa54ca90fc02d02390ac612d82b0a4332dd429f8b9aa42f03dc4e58ba4a41f0efc20149cb805e0dac4e5520d906e0efc61352058a6225a28ffce13025a32da828c1b920a147f68ae895f069147e63558304a3ef101c20483bf075947d60ac91f50a521a3ca5251f582b214aa45dd4a5235505ee45d817aa3e71a3415d82bd185b2fe491e4b0181262a5c2e88a9a8e271c4c616895293772c042e885eb137547ae8d982cea3c3042467082cf07320e1c61351cf95c20ccc55a514596da14fc5c8511995fe14e45765117952213b454050cd9162309c167500fa8fa4ed45124d15865a34527dec0e911813456195892e88cf119c68a4e73808600c26a5d3c1139533561be8ae0989b072483642ed8a9a042494382ed096d)) (q (ReplayFast.packedGroup 6 0x4d0c0738f86a6af0afc7e745659c563f8c2b253278c424b121c5c1f50716309a7efcb6908363f7a91dc06d00d2097a7c5c2391f15477604293269b473494715438b8a962da41c5841b04ae113a6bcd1dd1b452dbe30a8b6e95a3038c56886ab0222106c037936e9a3b2cdc06f4ad18c4a4d5c6bc801d01c62b4468e8f210c7e2cdc11f92a90cd24bb439e83490b052b46071854f1a3a161c790863f0cd21cac39e827720f23ffc56881929af34d5c31280e30b2235e415c92ef2a1e25f432191fc9af31aac07193571af2200c3ed86250b220d0c18292ef25723c847998c6b247646e29b8c88918424c6c8fe536f860a33d2977c54f010e4bba976c54f010e4bb29afc14f06414d5e31280e30d5644a2682c41b00610d76682868b06b94d562479228a59b1524a2c8c22816702cc1dc52b18c4a105c62052ab946236526bcc6b30d5e1a7c6bc51cba552472c12080309a0b1074a2640bf8c1208fc05f435d8a9e107439592b123ea0d722c1c5831a09427684e8b709af313ec5484d558c3a0a72683cd550b5e35e218fc23d16d2533c8b1831f0cc2341a2d8c57d0b61257611e91fc8b070904272444d8b0e18942a387b122f610742c1800703ba08ec018895d089a2a8292bc61d20391ec62a392230f6145ee044839524ad43fe31980069c9f18cca7447b1883a08342dd868b0f61105620e8625091e0e44727951303761052071c0e321fd45c611e94e90c9247f2338c671255543fe35581d52a2e0c1475250d3960e0cb44c450c995fe0cb44c2509d9796174c5cb40e38bc617a42f580e29c8725c41968aec82bf0ae411e9187269e257c016815e928b0df4a6247798d261ddc3bc92cd0fad214e2a1901c8ce30cb4192894481c726fc4d3869f1242214c42b80e313e518ee349863b0ce619c472142818c4202e414092c49b4f0dec6d34d298a9234a20aec48f02b9259e4ba89669857489c615495d802e25727c7c1bd1f1d420e311909c92d314c44b44b698b1a2da2379c4910de53f167e290fe93f31f8c4fc4ddf865a377a479c88911e53b3605191708f7714dc3dd446784ea119a069c0d31d99050e2a7814292bb02b44ae4f8fa106434a6ddc58b22f5308e99b8dba8f631ec46118f8ea13b02f48644ddd89da3772161c55321390b0616082c29a0f01ac68353538c3618545ba534f841a42dc211534da94a159a80ec19f20394d2e1be837916454cde035806f0a51337615c8cdc9b4f13c46d3532da43a123c74d5321a64228fa218cc69086101e6064807885ab0b549fa863329bd277e2c086230c1e277ca7646ad8d262e1c40186ad0ce24ee25c3c7ad170d1d8605e8760a64f153400b810711c106fe0df92b48423084400553218c3e185c52f439b87360e24682531b84821d4a98bc205172d4c5623e8b3308f22d92966c67125992dae20e872b1c662daa5c3cb870fad4c4e13d82ae8bef13d42fb501da03a3fb22b2c6210ac94c3631f8f211c56547c981c5630b8d4bfe490853713d94bf63648ab4a5f753b48c28243017a051297bd3fb08053b561128ed4a5d72f4c631527fa072288e95988e1007e49fa4ccca23133148b605180af055e48b2835d227174940fe1b38bde96130cb481f4a23a0d62c248358a22817f105c05f400d801a3e7a970d51b25c125de30c8976a5c34004306506985720c844af9068a5671f9c9df52918a920544107520da45604248858399070e4342158c03f0561290e9068b510c3e290a906c6190c2e28d25e9cce105da2bf416487588ec70c943b14b6f96de186c5e94a23852a288a89cc62d054619aa5d5c1fd24192e3e5d58b8e951f08bc45c4a8b8c362d42542c68b0c1123561be88d494d30814a69495983f207d4613493592b229a45478935151644e45424c2d83ee2aa671c8c2c92fb40e49484977852a328a4acc97712f9250e47092b327990ca64a1895906522aa296fc23d24c123364668b46a5b7514467652d785124b0284dc69521354b567ba80bd187105c66278c51187e34bc0b84943865a0c944a14def8732008a6d2c60b0c1a16342114b738c3e18645b94c439886369463f81251bdd4b4e1c7810a9e8f3d1c18e52c58dce182a950cc6f25411c6e660871b00614b0698694ab0a4d4af695e88d2a57f00c421088a492333dcc0368cc1123200c2947d21d251d4076339829c9423284480e52bd8d1652da95dc51126fe2dee2448b7a9be722346f9830ea567010493f52afa55e186430e8b02a55f288430a8a1ea5572aac194895aa547186c30e8a369be708bc09f8a269907320c0928df2a5432db430f8a58a0eb1b1c5e2496b81fa25aa50cc61b0c3a2862496d075125a288a947ccc1235924b683a892ca4f30e44a7f48bb82a622ec59f51a5a37a46ac0de831c909b302c3eb48158a7e4d5a096c12d026a04ac630412d990604b46f943ed87da213409288149d5304a47144dc9a34a1d343044cc79c52048c7584bd99b92331c0978ea894bb02240184a5797b2297430a8a5698a712dc343943a87df0fbc9478c52a3c3334c758812f1b9d1276193849c9b9b23746e64db5a4f236d26e6cdcd1d5e04bc66845898b1e16221d1c3a323c105b62c3816d23da183a495c6150c3a24aa2c4ccc10b1201b47b94d299a5238d4293527f91c2024405383448e130e143128708864f0c9c1958aa8a4e70cac7dd522f82a6) (q (ReplayFast.packedGroup 6 0x12e462983a3096e078c0238d4b09263ce225cc30501e61a8c35e86db0db20b2416684f30972478c1f244f385921a8c0fd92551a0607f48968fe323e2205a25ccb1903aa26cc8be84f2824f0d0c3f58126895f3a4470581291951129e34889cb2715074605e909681e703cc37480f3015a009408e801d014607441eac2cd07dd03ce18283d50dc203cc88f850307aa0c14079941502e20e941f284a722fa0f5418280f3282a05c41d282cd05921e142578b1927fa23742af8f9f1dfe33da253c50307aa0c14079941502e20e941f287850fd60d0c58c89a9199e3bbc1128f6a81e70b2418283d5097203cc35c84fd0dc2469c37086dd094e41f4332873f0c0647f227ec50301e712e48be82cd09fa465c079944903c207543ac44fd897245f4166898089730b3416483d502e20c1425c86b909fa011c1b391070e1a0ea227ec76f0a06008c175899e89730b340b889c3289212e48cb81e1133d12e627e84b893870b344e1919707ca267e3f58343133d270e1668b1907ca26ce0ea87eb06863ab4667812f1b95049ea358d970266049c630499f83aa157c6e648cf96764d2c58b44af9386267c4e281f3022a137471743d582e20c141ea84af2892011c4c7928303fe2724467498f8592011c0fa898f0d761ae441d90ce931f4a6466d867b10761adc88348cf93a20b340238785060a0aa481c928303fe047400f81e9138d16760cb93a9032912be18282c90b3a0f5416684af03ea07e4467917d237a52b408f90d50fd634a40d88dcc919f0f5416684af131e27443c283050a06233a4c7c54d2215233e1d18b19003e02cc2b0d2a701723f5a257c17107aa0b343c28305055240e4467811d095e007c35c850324f64bac2b088dd193a3c9494d8cfa895f0aa4257401f90b21ca400f8127026631741118c58803f007c64d8839844632c2394ccd9024e04cc636459d87ca1ae441c44af931e27344cf89b3138a1ca414b940287ab05c418283d52892167402382c9095e441c35c81e0895f0f540b8859d28920c144f384af03c1279e182804703fe27260f481e1138f1aec35c84a90e7d13f600b84fc8b3b0f540b883050b3a36d49a882c9005a0d9c08e86b9130116761ea8171060a0b3402381d5119e07d451884af0b3a487c4e344af8d7612bc6f849c783aa465c3acc55f0eb1233e3c282a92072047446743d581e60f5428149a1a4da108a48dc31b04f647f2467ca3b183e0fba41cc76f05d50f5618280f30d721aec26a8171059a1e14164876f05d6008c2af88dd07aa0d0c3f589a90fe33bc466882251ed90f5601188dd234a1fc41ea910b0dba08f44ae91630152499a3f8c0a503aa0aa445187f11476272446789c725fe33c228bc9a1022a279a079c171060a0b341d183e503aa145c279917d295a047486a80f30fd646046e64517860a0e8c0ea84f322fa52b486a87eb1d562f6458d8b2c897304744c043a3897212f434386db0d7905c61828e4d02e218a437083a3282a07ec8d1854d0a063fd458c86bd023a1a1448080b31ffe0eba1d1c3051c9a0e8c18281710dc218a472694490d7a1a2434281f703f60b348d18517120220e448d8df5088247fa4c0c1d509e520e60fd839d232e07544ef91ed234a07843acc8dd0166314441c41719c9a0c140b887590d761ae484c8bd327763fd410f475983f605c418286230b020b3472681fd03ee0b243ac86db0d6e087c1b38691177203dc7ba80b927211d660fe82ed0c462c642c090992526260461c927b189d05c67268171060a0e8e35c850307461d620b8c1fb0f0a188c2c08e4d28920aa40fb82c9059a05c40ea891b1eea02e40f0811f147626a248dc1d5234a13ca0b8c2a90f0a188c2c0839d232e49340ea92d503c2469451d891b119e05c24dad19f16fd13ce6278acb18a213cc0e28e9e933b267408a89b49477310c1f78859123a089c111812318b126a64e3899f136626a466589c492c325840e381c51599104e2af84131b8a237498a841088f328ec23b8479149d28ee8628a3a88c73b742318ee49d8f45d4839825e93ef024c4cc4997932e0a4c80f4997932e0a5c4fb4e939d263af476386531d314ee614494eca76b07544678a0701263b0a1ddc6a5056e40940fb83baa7670724a4f4f878d4a3e1a9d8d2031c7e0c6a9d4c1af254d2dae317858116d54e8e301860528f14e862c0872aa73b4f24726539983c60f029cbc375213522862c688a125bd4dbe353936ea72b102c4525393940e17545f151d98d2a476297ad07725ea46629c3c6a71e423f0c4b751fb8d9228525a4c21316913e1e15b8f87204a07d41dd41638d2a058a7c3c2b720721fde7c387f723f60bec05c811aa6134c249205377aa2e15e21ddc3bb1c7e45068a08f8687770bec17c83bb21e94c4687a90a2a50314244e08f9e967315340838b392a6548d608383992a6543c65e8853917392c969428b249bdf041c6f74b498d4a1a2c3479280837f4a140df8b4895d7122440a48d58d2a14fc46a46f3a6221d4a33dc6f315d60e7c08384bc8b3b43c41d484b882c7058c33c867b246a1672962cb7706fa2e725a4c545169102fe31592c50dce02fa5acd1810e560774a8988e70376408a4bac8cd17c5259e4ba89669693123c592496997a214ec5bb47d98d2a1f620aac1551691259e4b3896916b14dd6a5089f2a6e7294c29c8a46a6df) (ReplayFast.packedGroup 6 0x28449b981f90116526c0fa8a1122da4dca563c4610d6527fe71a8b5f0061279e18182b71f9e2d248a349e182a2125ca8949cb883a0442366ca810a722a422cbc6cd0b2d27260da92a68743021c1d0844e938f186441993e71f7527164ff92d893871534084910a93732f9c4ef8e4c936f0ae40a7928b294508de11b825e936718c4976916c9353056c95f499782b6497a4bbc95d22c60a248454957801a3c824aac4e325e9250e45b8ad118cd246e8868aa0897f3cc479484bf1e5d23ee35186bc91170ae48fe487f8572246a157c2af17a9211e0e3853d0af109e6a5d8278901f38e4aa9467b8a1a157a331cdd71fe5170e30c93de8953504c079901a850f15fc351938b259602f414383c525f1104e18180f2875f0adc353857f06061afc0fb81fd276e1b6480985a5172a4f5a1d3c5f112ed0dc64cb8b0313720a5450f42df84fa1244249848f0d1e1a2c343927b03aa153416f86bd07461b6461b81950296075c05483710846183c1208e4886e31a1c35e86d90a9a12443458ebb26fa19ec9c5821326e10b7e34381d50a9a49ec2488493091e1a3c34584a909fe4e2c40b85c305be49ec40b85c325c618fc22886df0d76104a16fc2870d0e1a3c0ea854d0926123c36c86bf11c217f418d82df23f909f6915887e82af18a41b881570846393405e80ab08da277c94a866882af18a413e86690c0218fc9cc81570c520dc413e86690c0218fc037923d008e0ebc370873b0d521cda0abc62904fa19a4300923d008e0dc431f83af0dc2546c0ab83a70a371414203415784fa0ebc334846d0c021b8491e863f02ae198ca8d92b5072e06fc85d85090a35198e13e86690c020ebc37082f682af09f43348601075e1b840ab82f79382536c230415784fa19a4300923d02ae4a741d786e105ee0e5c407451b83c2278428cc093168d0bde91e8047075e1b840fb92cd03aa14149da95171d2a3b0c1118e8482af09f4334862906e20ebc3708601247a4a74302804709ca01bc5d2945902ae0c148a1427d84fa146c94e862906e201bc17b932517490bde8f7827d0a361984a76427d8b0209f2174ccb71db20894799427d83f6222c331862906e246c49008879233a198428c929304fa0ac491e8047181a01bc7ff873d11f61cdc8f982e929620b3417b89431ad252142fc8c6b1d8a071c1dc90af250e211a4a1d00d10450ba607382cf05d2047a47dc06f1749222e31483710b0239343058047181a47ba407d2b50a8a123c28481f717f91fbe407876d8eda089c1128ed28edb32a41118c948c6b1b6431a46fd92aa477c0e38af8826304c409a8c468ddb255c0e3925b15f5040624792351af200c496683fd02021db22b2c54d232e50f47fc84931285142e3a59356885f3c84217823d001910be2178da30dda1a9c2c388d30a16453c8d681f28a17142c2c386a71115142e353858711a618fc24785650b0e142a376ce2b0836161c31f872b11a64e1c285c8af23ba464a217cf210c7e547c568896f20ca4c343438669046a47ba1e3c047072e4ae2175c093203907ce37e86a7261905c63638fba813b45445c8400d801a027431592ef257204862c08bc681bb3e5c5d6409d83e64ae4021803f01ba3b2c023800d0242447ca99809d0d0e1a3c93d86fd25ed04860f992b9001a006c310804702421b840b88e2b0407479c201412183e64ae4023800d0a0a102206ec1f3257200fc02181e50486048405480b901b907ce0068e4d03ca01b40f9839b23de4e8c33441f3801a18a403681e51c9a0e2437681f30c82080c36d866f05622fcc458818e840739341078bf883e7199433486db056237fc0c940dd83ae0272019c7e72571003600680dd0c564bbc5f392b8801b003432182770cd100360f986db01ba01ec95c85d7008600cc767943102ce47b47ff8ecb0cd2181485c800c83e703740b38121223e4a5c72690e31d9e00cc0218ecb001a05c631086050cc9003628584d91c9a3b3c71580df240636247bb8cf91f263c040f98049018608842178f2300ee2c546d8873d254e1c041018ff3001a3b0a06ec06d0dc203743148121222244cc2c0918b26b646747158171279d04860f2824323de23ea06ed2b9007e010c023801b002e1b8411793d72a3e26a405480a7015647b46e98a51234e26dc88f852f078e048406e828b05d61fbc0528b1d07da28fc9398ac681bb0ae48d380dd03024c2a4d4cdb1135123ee32188fa93531b844f8499f89c24c62346d1870d1a08324c7c39300f5260687e908323d923761c98581178e4c1c3178b7f21fa02ac9588449007e375240ec69726891d661cb8afc8e1b08bc62f46e99fc6512422343c186860d02063c0c71ab5084690182110781115622a84271039180e93d8e3325e6192a093c0b9024d13f66278c5109fa34bc0988c5689fb31448238c3e89e7138c26e8b8c894f13bc935412d825a3892157ce231889049e05382ae81e70c1407986a3059a12e4a2f81270afe0b2427984a70d221b6c81992172721049e1668305097203cc093945f0d460b2427e8047131e07fc85881e9094d13f6a9983a30d161aec2794127860a03cc35182c9024e46342c384a6824f0c1407986a30592478c25c82cd0a061af41f286db24a2049a25cc30501e612e435d858709e70b24351873f094e352c96580bd102d12e6166830501e61a8c16486bd0db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b7c764836300ef0794866404d806e07547414049806a379437c8703019201dc0b381d2807700ec1f48c928077353421b8375006e3a0c026803b1bfe01e201dc0371d06010421b80c90076091489f870b0f5212043268560807700dc7418dff1db201046498049086e032403080390102059c01d87010e161e043d484810c9a0aac0cd826104ee1e4c06781a9034a3b947768dfd1c963b7c07783c32379020601b933d1d0501e676c806b00da01bc9cd8e4b1d9211241868894809b324c7688d4d01a610dc38287970f4a201c7bc82471dd23b243028e531dbd010622d84591dd2367c77240379926070c0978b3d1b66039c0208ee5009a00dc08e811b250a4dbc05d8e4b21b2546c76d8edf0a1e117c7704037809a070c09a8ee300823b940978db3167a3b742318079010203040ec849b09623b6c9258037037a3b6472580630342039c06580491296031c829873d23de3534122826d02d61baa063c35b006e018c0d080cb00923044768826701a21e24388878320aa51541bf8383076a0edc30d84c5099204743ec82d106160ce2060c1bd01ce042408e85050d4a0be2040c1c3010101e60e1928516790136097804c80eb00d402480610e4a1c9c37d870701423a04146807480bb10dca12803a809f0454498404d859636ca01cc0390156013485d8e82809b070c020ce830b0a324a01ccee10156029c0548ee508b200e42b78e8317da036c6498d4d1da201041f38ee101823b9c38b8659211d010601c80411dba029c05480ab1dc23b942b78e8317da35342b58ee3086e203a020c0a7015202ac7708ee50ade3a0c5f68d4d192600d406d8ed107ce010476f804d084a11ec21b804f1db63ba40a2826900ba3c1c3ad405d9dc210dc76d8ed1048e01cc764804703ca4b344918669123d01360208edf014e02a40558ee10ade3a0c5f68d4d1926036c7688459009a091c76486051dd209a4329882121b61e9a026c0a7015202ac770856f1d062fb46a68c9301b63b441f3880701a61c12020cee10ade3a0c06d8ed1014e02a40558bed1a9a324c22c83e706be10ac0208f9b0e0a1c0482a878129e2155420640419dc210ac1f380c1081e1e5c3c086fb0f423a0414a848080733b84772845907ce00e476e80411a9a017474180db19263b4401a804d1dbe10ac4c78079051a49f2026cc9301b63b440268ee108b20f9c060804f08fe1e8c38186f5100d013e06d8ed1192601840278ee108b20f9c06080a7086e181476d8ec904c6031c824874f0e1e49bc0d38dfd1c9603bc08d40c7848e098c027823303b63f2406980c7034e06ac72580ef1bf9034e37d871680bb324c0e1805c809b3ba40268ed10dfe324a040c0811679028e2868144810304bc1d0404d80c2013c770845907ce030413484830f421e4c84381ab0ecd010601c8edd009e3b941f38ee101b2035c7688e83009a3b7c03380411dd209a432980d280833b7c06b8e8301b23b44649804f1dc23b9422c83e70182028c76d8041084a0204222847f16ce1e8c13382630f2a3b6476494b51bd2392a051c4550f461e5477640419dbe019c06b8e83034203647688c93009e3b841f380411d92098c40f855b01a5010602080d91da20f9c77080a304ae079492692b9001a3b9c4918659139a0e24866455b8b4e1934719404d81b23b44770845907ce2b1c06b804f1dc2116406087a10ab6036432240399dca013401c8c928c8b1914768403980723b7c3228ed10dff036c741805d80ba04bc6d9464584d2098c3228ee880bb029c3e640399dc21164053805d0f4a1e8c37d87030dfe3b4406c80db1a9a3a0c21580391b661f3687a8b3c8dff0f9c1338ed90dfe353464987179e0e3a0237fc0d719263a0c0978b3d21ee36ca02ec3e71dc2030423f842b1a9a03645638ed0809b3b847728459009a353406c80d71da2017464980491dc2116406087a10ab7421c59e92851c9501761f38ac71dc101367708ee508b20f9c06080ab00c201346fe804b03561e4c38b87a10f9a11fc212843708563b6c76f85630a1a156c2608deb1dc501367708ee508b20f9c06080ab0152028c0268e831efa324c76880351422017437f87a9158f378c7734a1199263c1c768498f992600d40248ed100c23b8422c83e7018202a4215807908fe091412387a11d92421c06791ed1c960c5c76c404d80c23b847728459131e01340248c92931f0f9c77080c101561e8423f84371db637ac771813519250f9e77083e71dc60fc477343e79dc202ac5d38ee707ce203e6f58eda8ecf392c9428dfc8deb091c322c6051d91161659e812f1ef636ca1d0d0f51b65092e3228a1104960d74a0c424b8c8a18945658245142214bc1259419083a2784911922507421c6a125d41904961914565841d0dea38ac2c29119101e37cc3b387dd258e4dd237ac5851fd6092c3228acb0daa446414b83330dea37ca366c6e1247d092e12586cc901f2f2c29c8b968497092ca0c852f1422191491189e10c4a279c894424ba83240c41254585957a14e455b424b8496024c878424b8c8a2b2c508852f0da21b549ba8585223243c49128293158e200c86b8751189244541254585a44618ac03d838d131e2f1c9768585101e22c40a8942128b1279e3528303056e409402189e70fed08a611492c68e371c6c0f2871895972b2c32249c582a608f44e24acba832) (ReplayFast.packedGroup 6 0x11c1648367082640848ad81d303f607dc2d0938d0dba19bc2a8949d2025117691589c282e70cac30e875102e6481a191c14f16d2330431284e520a2182a186c30d02fe3fc2001c06b00da01a4191949d0005115634a90c6888b46141a18156886f186c4a2443181261aba215c29b070508a62ea82930451103e20e803b230110362788d0c87ff3f1417840d986063e1a069d36d01a603621fdc47300750f9e15b831b12963be40f2920302b6010c8a3430d835e0c321ebc69d133d0a06057828087ab1534906437f91a64c9a136c32b06fd03c6078826c87a714cc89543c38b16452a004c64700110ede427824a876b01b498d43a989ea22a21d2c697170d0e8634a89f8822714cc089439da66e10c21c1c61720bd0dfe30c916886ef17941fd436d83fa30b21adc53b24210d362c3858886970cb42fb42f589de1b941be942285e3104c67042879a3a280a134c1fb16750366314826926da0a1c1c780d885df0ae4370895d0c8644e216ac6170dde1e743ef952906f215ec16a42a3a2fe53520d0c7ad0f7a0682134c38d050d08de37091b084071a8c311834d0405068e357880310121d4437787ed0696323a0cec28d00f505b61c4925482d30e742a58a3102d1058605e842281cb0a8c11b40db883a18940b685470e76265c29540cda1c22812061c3ef05c2478203ace11196a04946df401180220ae4444807503ea07e411e9187232a03a4450803080eb00444448075059a010c39d81f7019a036c96980c281b7393403a40cd911248bc65540c3a98e29c4a89407580ea004406d8a03059a010c0ff954b248e465438c933880eb266c00880db1112030c166873b1246188c2c082b900e9030e06d82cd281e248a03ad18d276e4e62008c2cd0572010c03a8011234a030c538930b275d030e0ce81e500862224aa592d321c50046177819d03ca010c44480c30022309c066838f2a95033602190e30339030e03a819d03ca010c06d82b911124ec42d386a700520bec085816119de1ce42bf85b714063b3c8838f571e26330c6b78e1f1e7a3d1468a8e6f04d20334030835b0346415a03ac19d03ca010c06d82b911120c1c0b3810901fe43341b682ef275e1e340c4831d00224ec41788d251c9244c426c85071e920f4c7a08e6d1ada3c3c65f8e1b08ba068c07280c300e9004606d82b9268613642838f0f00223d3c0fd89f685df0bbc15c8f8f1e8d0bbe17782f511ed0db608482b9261e0ae48d293ae833b0ae44af832124c21e34084850721ea0ee206dc2b90552049c06d8ef904b6094c0fd832110fe280c0ce836d0f1e540c1d28f3d1972233a1b6cef9008622240fa80e900620ae40a988a0833b3be415c832101d207d4021916d18e2067493040db8552074409382b911120c141b680db000a0c6c17081fb14060f521b6d17f154d0d7e3c28232867315ec2cd41db8dc20e4c98381da8193341c6c7405d81920172186c17f06ed0c2e938919885bb4e047fe42cb8bce167a161c4ff05570c147c8426b8722152c27f8109216240e413588db21463dbc6cd90a8851b1604a6d4277a51a4bea136c2dd0239098e78e8f70822f545c761407d80fa1f4c20e811682b30a245984083992e425203ec62b010601f41ae88e7008e023420e8dd680fb151c911862b083a01f464591f504823b34373407d8c56151c20e92bd144e1c64890860d1352056434586e70a4a01f4331408384ee10742a3922304da020c8fa8263051a2fc48d7915c851b1074136825b05190a765868bd103922632146d46f04c509de20e825704d9098e2a3933704c6151c2928495266e09b4044932521a109b63158dd684c7151c99284192205098655094e8848f148c7da41cf839e527c06a83568467081401a42038afe16946f58d0283b718a491e840306da080a0e9c047075213fc5ef41a98d4a4f820d3c33122be319a0cdc6150c32296430b861516da18545c8819b034e1b4432681a510061eb43de81a10c2a272c5df41a1891217320cdc6150c9a066c0d081a7034a200c3d689870bba2efa0d3c6151709068630a8b90833718545c8864d0da213d40cd81a510061eb425086750341069689e86b2833718540cd41a189ea1ac440187ad0c2a1b447fd8375094a066e07e898682d7330414041359b6221fa077c08504bd039e3c2803481b34954681804721d1034e1fe8d0281a3094c43f40cf99a63aa475840cb8c360a72063d1bd295a4fa429340c1a9a22762056ce9b001d0206875830080f30b0c2b88b8a80ef11c41ff404d9dfa16b47c1404b975e3cca024c9e5262e2a02022cc9b107233e2020c7850fdd00ee8bb855e8073005c1639187011900de1fe8fe2806b3b8401b8e8303aa00d401b8e83007206246d98c93024a44ec6fe403580763b6c02280490176324c1eb8deb1a9a00dc7418049035e392c0da8ee51dba2e9c0228dfd099601dc76f81b31db200d40568041009603240308ee7009a3b6472586051c323b2203bc42b102101367748c970c9e119a024c035006e4a9c7414045806e3a0c9738035992600d41fa8ee6806b01340b38d4d00763b6c6498ed1008e00d476f806f06c61c5c37c87031a2e01dc7644035806e3a0c01a8dfd0362353401c8c930856248c0244035809a059c6a6803b1db6324c01a8ed1019204946d980451dce248c00e83f51bca1be438190711a2e)) (q (ReplayFast.packedGroup 6 0x439c16a87fd0bd209cc29d84f708ee1acc401880b0f361f5421f82d70af109ce2c881550d560ed40d280e315a248ac155827f21ce25fc16a87fd0bd2070430d8375150609cc35743b58382186c04380e3034a055456883b5143a282c515869f0bd20de43578e3110122934377842f149e11e432f829b08c50ed60e08087034a05547dc80e3146614ec30d854d0bd20de427b84770d5e200c405879b0faa10fca3682d780e2070ca0041c1810e2b4451f80e3034a055456885910d5648ac155827f12fe439c16a81c10ff90b567e4826b847a189c2dd868d20a218320e0c0e315a2069491582ab0a9a1aac0aa81c10a1245aa0e0c0e30d5605540d28ad10b2248ac155827f04d613dc873897f0c4e31a466086090c1e18cc11782d50b622b840e08ab3117229f20e0c1a501c615346f886ab03810b5656b8ab1117229da155c68b0926123c24885b7269e4774018426b8bd22b4454186af10121f945aa8a7904d616cc4eb426b81c6069456886ab0a9a37c45b081c1885e1b8a0d2cad1034a2d9456881a5171a0554588824b010e164430d919b04d60704515426b8bd210320e0c1c1165e1bdc16b41a582aa069413585d30bd617a44e8426b82aa2b4458b81a509da17a46ee837b0d6619f47df41a58556055456880e3010e09ac5878a75034a10dc0f789d2834b13dc5688a751f6620343bf88010ebe202437788030eca1a7c2f48a35169e0b545a8861508fa069432d8e4f155d0b5637b8f21151e2aba135c26b0bd20b52135c155010e16440e082d7145209ac37b8b1e85ab186c27b83790d6609ce40187db04e50aae125815515a2021c35584eb05560ed456a8a1b14ce2b2430d8c330c4e1a7c2f484771c621ac4573880310121e6c16a84390c722ba21dacad115c2164430d8c330ba638c42f481c105ae285c37b8ace8557055435584eb04962b4456c8ae5171a2b3430d85e91a1905560aa83b505562b4457082a115d9109e8aa86431f510aae0aa8ad101c61aac56b82ab15de2b8ca1585d2876b0ed4071415581c605541dac6ab05550696192830f29ae2d2c3fc415595a206942f583b502aa27540718ad1010e28fc0b9924510061eb456885eb04961a4c97e8427064a1f5c2ca8fa113a5109e56885eb13550ed62f185eb0ba2092c349861b076a109c1508b8d13b2200c26d91e50fad136e19289ac884f27741da861b04961aac349837d084e26bc19286d70fd21dac88b84ed17320c3c8218ba2884f1b2455c43b5884e0df41da859285431a7415084db22f1164e125808714821bc44c94427810e291c1dac17301c50696213824b15a2021c3498fb90d5e200c3d683b502aa28fc0d286c9113a29fc5a98b571f42121c2c941a595a206940714437946a05cc55743b581c6186c31d8fed06fa0ed2213cad101c6021c1928fb90d5e200c3228437084d191619281a5147d190e09f840b0d19109e1188a46876b291c0b991e484d7186c81e423182e62ada0d2cab502e70ae44bb40bf8bd2369a043c6ab02e6069456880930c8a152c30e8245021248ac21382b710061f6c2cf8599010e0dd42bd8625274a44a40a5902b017d05ce0d28ad10c8a05cc30e8245056e248481e89890d4e256c55182eb15e646b42bd85bc834b187412281a501c64d9c32141a58c8a18742c8869304d608c40d2890916e214ec3318803100a2ca45608b07065609946898d11014a2f046f7922f02a60ed433acc210641198e7e684fb16021aca0d2c645085e18742c8913d034a0dd44148427a2ce1aca0d2c591227a191408482310a9a18741228e27004613549599379034a482409f880306561ef457a907715e108c613586450a9a1874122859116ca2f2c2178231179e178c08489f3052a2ea49598c630d3a04fc9bc8bbd0d5e55148ed848d1006109c9cf426b8c3a40f2043c54d0b22042414f92eb207223842cf808706ea389c13590b88587042416185648c8f0a248eb4645848a1914195900f15462bc45768aff1136154c2aa8b3f15e91916122866301c6191c33a89570c89198e04986628ceb178c331c24b24ad191e125861d15a2191c81e8b352039191e30e832b207a164457c8ae715b626ec2e94645849618741228a050bd62b4480e832b1f622bec2e98adc88a3153c3128c4108a2021c2d2417382ce09142c8832f0c3a038c049901d0a6e092c81e91cd02e61abc34c8c630ad105ce29e824b0c3a200c40687db0efe16642bd864702e6253c3228af882e705cc836464784964bfc4f78645a6c64cb22fbc5f701c6186c04986450c8e0cbc42946478bee261430d80e30a76190a322c5f7125e038c30d85430c872a8c17545f794b227ec5e48b05130e0724149906d285230ea057c06d00de02bc05892128b9b0d0c3f591228b6f00bc313858f047616822d2c06f1a091686305904d0c1d01a600e806900da01ac2da924710b9162e2be85d51aa916267d38bb6898734ac2618d7681e34fa407886908b0b11bc7f0425d84ba51a22b8c5d50e8901de03b8b788ab726144b9855512f5154670681251961141e6098fd0809f25340e3804e89e327445a2829527c51396aa591ee899303a40be8c7080530adc812802912b1131627f841289630a6c1498a4e894b075451d448387760362240c6c9064a40ea233c32d219623f2231cff71329117e1928e8686cf0c0c8ad80f283a7) (ReplayFast.packedGroup 6 0x395a026c8f500ca013404c807900c2357c0bf8e8d039a22aa04cc04d001e026c483809900c60184032900f115621c444c83130ed21d541368f211219026602680790256032404c412b830604aa0a4c18327ad0326030806501910516149885681930c0c6ac409b8b4e013403c806100ca546c47a88e30192026c43d40c99156060c0bf812b019201940e68e8a82574f5c04c40c9a7ae0d0a04dc4cb250a348204cc8ab11320ccc447404d801e18147e18607009a3514483951b1ded0136303800f009a1b844808243005e098c6e9404d8132013400782a9001e018404d890d0ca6193c6b2409b80c2358c48688ab052e21c204cc6070bfe003c3028079030e060c0bf809b0dbe23d47f380c902fe0262064c6051f8615bc2b692850192376c0918e3681931aec35a910f120e546c04140999d262432026c079001e23d42ff804d0c0a01846c3856b0ade362c6a38181035e1b7c8d192ad0d6a24340f8948b1acd013600788f50c0e17fc3028fc3030e05fc04d86df1fce2434749856f0ada3e6435a8f9d221e241ca8d804c80f301e43028079001e018c03085ff0c0e026469d8e7f1cee026c7f38e670ca6243204cc0790c0e17fc007806300c2026469b8e7b013624347f383191cc9026e370866b120241e204cc0790c0e17fc007809b11ea018c030856f01322434335890120f23ffc696409b8dc223d448680998ade21c4455806100ca0b5203cc06300ca397c03c8e5b0136026472e856b11e9026e03280631cc6003c04d82a91cb63954329886d0e82229a04dc6212a0250549988da48133018c03286bb1cad01e603180651cbe003c30080791cb61b8436c81b700c601947f38e551cc219644864079836e018c03285fb28d2390447a856f1cb5003e00780790132026c03380610192360204cc09b0132003c03c8061025602f405d846d08d20d1c0a68145238e4ab430386910d4a1a8c0a48906825704ac0a6c06100f2019404d8d5f001e0322095c09b001e01e4030860502561a9435189072a3605267d580c905ad04ae04c800f025645d40a291c7255a09c20a2c09900f2018c0308d3511562264199888f060634ca095c60500f2017c856812b0a9e4aa40a288b10329051695490ad00f2017c0d781491ce63262095c09b0132003c03c80610ac60514095816511c603245fd8d2b1aee35cc26184c711ea019c46183b50f9e15cc45588cb113223b4192843511b104ae04d800f00f2018c0308d3b0193238c47a855511d9026e007855e812b018403380bd08e611bc2c38095120d026603c80990136018c0308065014e02ec0a58d31225e2fdc4a5409b80f2018c0308065013608f4698409b8132294403c806100ca026c18b92531ab24a9c3ff86bb1a7e34840958d5c81373e2c0a780990c4a4bbc8b64099801e09543708d0b081902566c282191aa1003e4e2800f00f218c420e9230801f1524aa8807911ea003c48688cb00c6018423d8d36801f189c2a4807900be0fec473800f0d161634a308607012d003e1fd88e7015615243138151029a01e402f809528c210845928097047600c4021842100be01e42a48627012e181405480610002003ca8d93990191003e3518d450d22003c16d8c31024a348a04bc25f085e167204ac079029a189c76385491be2554403380610d0e1a3c2918d810c122dfc47193110b4e025404d80970132019c0308d27099613046ba8d7f102e16fc35d8d83079e354470b82ff18690fee03c814d0c4e017c033806107f61a2c28f85231b0234646ba8d7d250a075c6938d430996235a1fdc62702a205342a4807900be075c0cb85d7085e07d4611891908420fea217c2cd19e901e604580790dc218b46859501081b092c031806700c223b446588d122a21f043ce840d087a0df4130440d8c3609860fd88fe84ab098447a407980f223d4486808b04aa11ec465425580c6019c0328e751cb609543028e651cf60c663288e7885574f5c07f89e680f30c6436c86e100f20aac0a6815100fe02141a686090c1e08ec81192cc876b23b4820900300c6019c0328515113222ac340946486b70d3410642ab86321b8447a808b04c3232c031806700c2243447688e30876458483b407984ae0c6494e86e10db205fc03f808503f623d4130945902a6053429192cd08423dcc7f2891b0d4a1adc35a890725c246f403c85d9080e1732130c8f5063207ec370808b00ce018496782611132243445588cb11fe0c9421d86950555098603f808500be052c0a7826111be43748af4319830e37c216bcd531b1a16bc6bb42d584da50a479b4233910608cc42240c9920e018403280c905ae35246a786050b52355a064c90705aa01840328d610c0a032216bc0610b5616b46bd860510f50b56033806121de3542155c79f06b509ce1398be301b209cc5f193d70d4a0c0c15b81f727624502139cb0705560b54406877f10061d4413982b71402296c76b8331063608bc52d800d0fda2f8216ac09305a90aae04982ab05ab515c35742ab901a1dfc1398b071402262452d829311f909fe0fd8bd684e709cc4c490d3160e071413f880d0efe0c641a8427f9f6e2ec2139d259012607ec5eb8b710c3603145cb845d0a9a2ec4a2b8375136e13a438e83d5168107063178be7225106962c886ab01c62b440aa81a50a9a070430d83b524560aac13f837512fe))) (q (q (ReplayFast.packedGroup 6 0x2e7a04bc49b04950176000849b11d22f0c30a8097178a178c4f6829b00ba1b54a0b853f0ad248848ed8ca3101a116c3bf81cb1d0e1dd413a952b0f521dcc23f837b1c6218f202ecbc313da0a6c04b8bc50bc618540708b5d00ba25ec196877911f903865e189ed0536025c5e285e30c2a0df42b4863b1c62328c192832b178218cc55d94e9149501760b38bc313da0a6c04b8bc50bc6185427a86b31a1a391c4018809101a0dd41bd87510dde1dfc44080511496116ca06805d249d025e0a28bc30c2a27b42f380970d9e19e45de80e112f607340958e8714961ddc3ed859681c32ef407082b902ce072409581d5149603f496f8bfe812f051424d88ef0c4a05344bd854f04960594192832b1576292c11e808b16d2025a0b2cbbd178627b414d84550eee4d720a6cbc313da0a6c30a832d1b421ddc47e41498256292a0a2cbc313da179c14d8b5d06fa18543fa847b1779050e30c81c92a920192095caf5048a0aa45e18bbd0c320cac4f68293039a4d743bb812b02862bcc0ea8c0918164d020a1c32b13da0a4c5de935d0efa1f543bb87db039a18640a18b8304961a5c27787d7118a306c5ae86bb14a1050e4f68109098a153425e82ed06ea0b2c5df412b982a304c74787d703aa3e241254129825208841138f0082533b5479140db844a37ea064cc150a0d027e04f8f150cb23d3204fc64f0ca23c3204dcc9f19ca16bc67e409584b24ae203cc23d1352461a033c54f0032005c3f385d70286052c0eb40658eee3cda031c62902a648bc2c090f3001a19d2030c6972209017e2f3837d298a1fcc21540018002017c4018061013610c2030c85700be200c000888f0d3e3ecc35785eb0bea23fc45f814721ad017e02f806300ce1d4439788ab00c2019403c81451156219c8ac882480f31cd404f405f80c6019c0fa80951df2017c15c81f91462457c00087db00f21a442c3890704c21744000805f03f207d451886910b0e241c34d857b019101e61718078812b0ae402f81091142042a031c067012a22643b2800103f623fc31387db1156017c0318065064a223418a888f0cfe0acc33b809303f20324343859b19be0dd446588db059a0e2a064c1f90002017c0fa859b19be28c495583751196040c46d40958ea222ac0308065012a216c7888834812b1d44455806100ca0c94095887080f347e4000406791a201e406487bd00c6019c8a880db119623b431380010d56017c20e81f503f23bac71a9513230206ec37188e716b2159c37380951d9e183206dc1fb01931ef402f806300ce03242c0812922a2052443088650a8e4e840ee828323da01f41ae80db16d505263a888ab00c201940a2c32b0257051412441298ea222ac030806510c60cac1248293107d032647f875111560184438924f10ad01e603c82610ea221c4455806100ca0cac12740798f3601e4468409f8002018c47688f522aa238a04dc69d11c501e603380610c36464202cd22f17490006455800100b221c2000c85700020cb4031806100ca0a4c04d8079049a1b440bb87330efa41b204dc1c5000101e63aa877b20d90006000882e80b3000441788ab065a0164476806300ce0184471848d038a1eea02cc9150002017c02c882f113222ac19688f522b2072403c8733111e1df4352830306a20cc41f392c880f3215c45582d1000220bc1968059113224548ac81c90e661df474382ef12190166000882f11ea22ac192891500c60184032853d22b207248ab87310e5a1ccc3d790410efa0c54340805911a2223c23288570dc23a1c4864059922a000402f888f03f60c0c01480d8809b1a54974400fa32a07e411c8e3506b1000648a809b009a018403282b900021a949eb830311ee0cfc0078321013e3562007c6a5060623dc0318067062e01e47354001809a0ae404d800f00be01640a780c9059e04a400086a30d6e1ae40798a5102560b9c8e68bdf081104ae15c831b142633b2094c2b909521314713918f078e0e1c660831b1116284c3234001809a032402c814f0572469404d800f00be019c0308001025205fca53927b1116090472484511342349c0928c3482530ae40a791a500be04a4095803f1982052418d9121289602420a4c2b904823b3c7248e4c8257019c0308d270246350a094c2b9029e017c93681291932268405e888b0c0e34e2094c14f057249b45d2803f1d9e160c1918a131341000602680c900b2053c15c91a50136017c030800102fe00fc6ca812924da1262094c0671b3236ac0948c4a8193013402c814b05724694142809b11564c3c04f806100ca23d40e68d3f1a7a347c18b8d4105a6223a02cc04d0572469414288ab001e017c031806700c2252c98583212356512c120805901fe041445880c90256391469685a5012104ae351890700c6073462a86b904650326031806724da379c63a81291c89016684980590dba1b6c01f92748137013402f82ab01330ae445d404d81320c0c04c804d00c6019c0308d6b029239aa04cc899001e0134455834300c6019c0308065064a21c44478333062239c46b88769030e1d5413691a9121901e6352805f00c601849eb80ff06060adc699926d174a3b3a026c00f009a0184032900f115621c403c87770ea209b4006890c80f323d442b829326b90136026929d00c60194455889900f20d0c44783331cb101e603180650606) (ReplayFast.packedGroup 6 0x2d40fb8cdd25a629c20e9c1bb03f63c7439e86e123a6078442f8ef903b607a40e986b919da03ca0f4c393082507863708157088248ca05ac1fb0169076e00690fc837718a4370866e81a7034c86141b7a64a0e720d7cdd1053a3b020d4c1df196d061e363911a82530c147894045825201120bbc15317d215243f34003800605be0a3801c800715fc35380930d56007415b81fb03ee07f405682cd0a0a11846f08003080a00c487d8728829b4c8430f814c82cf059440186930fae1b1c029416581261acc86b84310d361a745d8858711ca1a64339801d056e27ac0a38691175a4cac88485bd1491053630c8b7481d70cec3b880ea82932f240a2c08714a504ee434808711e10006000952a81ff000484840eb80021c52056c0eb01fe15fc35385c507be22bc10a83bf0afe17149838623244e461487980ad1c6a158a075c57f07861a9c31192271c9a0b045fc80eb059d03fe2bf86a7077e16fc6ec906a819b03348468a250536266a014c07d1fd1009607f87f6803b0094181801c804b008428c8024803b053401089d1168a00942f38b3b003a0ebc1dd4025804205345a289d1056e0514355813b004a05240fd82cf1676004430a903d120a0bac0b28b27113e251c567854100522b220b2c14920a6049c1298d6f236641cc73785b502de24ea012c13b029a00840a28b4513a2029401281fb167618540b3829b12ca23f40b2834b0eee14bc29b8b230fb64d54029416780422b4a012c2cd02760514010814d168a274445182a909e232d46df802502661acc406877f1d0e2b4a09dc1450d5604ea0a2c14502ce00845a341678d4a0c0c36194130a0505160b38021028a258a0b3c02102ce05145a341658c2a1a5414d8466829b00840a6903103aa258428485191d4a323476182cd026636ba0a6d03102760084818851882930aa42788f12828b008418181d512c23a9209dc02113a214244e08cf91e9e0b34a2f8cd91ebe0b94a53927b1efa04a2012cdbf025e32d2010c0250606008428481e0804b343c010c13b02920534010836125860adc0238f3880430d840a292c3056e009400b802128923f8c05580bb0ec20c042dc919318560eaa0a6c13b06c24b0c15b816528fe05320b2c13b0b0e51220a4c13b03d205220a6c0210176046a0a4c361078a009c05580bb08d230ac68c862521cd05160a2858f00420904308414591120d849618145002e4a7c0a48dc92326008400490e882934a7c00b83610b0e1604a878c3c828b222415b8e4882770f9465c83030a11044e5ce8bd1131a044c562412b960a335457640f194264202070c343289604d205fc41b11b90286272915c80bb07248534053812e2f1402e8b2b01422bd405f80e103522efc27f8052817f025c5e280a10d4a0c0c8da812b149607ec06c405380a62e0a050c9ed151a02fc5e080a1040a0b2407340bf951a27b457a8097178a017459588ef0d4603845de8bbf00a62e0c81784ff22b61b6c3618dbb173e2f0c078811509c6179c71e40a18f0a2a3457a80a115762e7c6658bbc814327b45468bc1040a039c57a8097178a46940508bbf00a62e0c2628b9f022a38042718bbc81431d7454689ed15ea025c5e2805d165623bc09586e1046e2f045cf8205022a08a45df81db1f8a18a48f98b5d26922ef45c186670c3e332c34b93411576469460140978ad227b402e8b2b11de025c5df80870bd6055452586af056e200c3ed80bf178618548f48fc1178215ec353869103ea0284087c1f9146102fe5df80871496017459588ef017e07e40878b5d03e6186c81e8bc0821f07d4313838b0a960e4491c40bf977e02865c1805315e9025e04b8bc300ba2cac0fd8a4b177a0a342c08e4d1706092c5e3837513be13b45ae800d0d62187c4bd8803065e0e9204bc1fb14962ef44f6805d165617c430c829523b611ec82d8b5c80bb27b40508bc50bea025c35988090e8e2bd402e8a4b0526016c116405d81422bd44f68bc50bea025c359880d0efe202c38f88090e8e016c02e897b11fa0714145813d027603ec087822b0402129202ec0a1017e2efc1e78af500ba2e0c0fc88ef021215340fa8509222502fe4f680a1178a17d404b86b310121d1c02d81fb15ea520c52540a1814202fc070c1fb149608dc09540bf879e104c4f6805b177e2bd405f8bc30bda0a6c65a8561177a157c15340bf95ea028436686a300a60d9c5c140a193da016c4f68bc1017e028406c8a8d040a2efc5e186150ae1028637080e113da2f042f080a081c32f0405f8bbf0afa05140708a4a828b025c316863117860ddc5ae40e1978202fc5df89ed0bc2025c96387e10f2203845e1862b16ba0de41fc83b3173d038696387e30e92509a05fc0bf03f6052205fc9ed00b62f042f086e10c52028605082d121d902868188a8c812f139c5cf405380a601765e280a116ba0a845cf405393da01742c88b9f20622a34029837506fa2d749728e51177a332c55d887f1d9e1814224405380ba2e7c04b80bf21862f042be85d500a6166a05fc05d20622a345cf8487012e135424f8bbd0f6a0734665877f20da2aec1778a4a8143109404b805d0c9a23a4568809301c225ec4f68bbd00020cb427681c90d66498c405880d0faa1dfca5e81cf27660d5c22c81ad051e424405080bf05e5038602e862b010e292c5de808b15a2024c27686b30d96)) (q (ReplayFast.packedGroup 6 0x172014c59101020ca401485530496075480c808d08c20a747568b0d1d42250c47c8a071912088474282e5016500a60968081018e114c0ea81af140e0204586824b176604c4530918122f6125c01441318d2a4492096c081025a031c22981d50dc60a740d78eeb0552266474a412d81022ecc194855304960234230829d08962f92046c0c701020234096819917a104b62c894ad02d10236063901903aa164404694ad0259031e0988bd1018e02040ccc16510061eb45c68ba924822612098c0c70b220232063c13100a6151c063819882d30d0c165413182620d0c0ea85f902d104c6286808106860b045c681d50ab617e407e8dcb026236a2165c3051286448a160d51103330d0c0ea812d8bf204b2040c199010107ae0ea895306e23a5a0b4d5171d5d055635082d881030204160815505a610540f5884903ee07f41c6816885830b4c160841500a602041c8854b12f2051c6e88bd1176e138c5db82d50c2618c443a82cb0d2a2f7216ad3db05ba128c0e3893685a71d6404082c1082a157c169834305a90b4e1698dd085ab0c144a18f3085a7055406e42c1858204241c886250a9652e404084bb0f961a2c24982d30026160c0f3905123950b4e31292ec8583189416042cb8d8e1f5c3e88bd1205a2632162c305053a075475142c18a96051c20a839129720b1488582c120d10b1615c8147082a4984160cecf24f107ae04b8934820748744ac408d9fb60362040c0810c620e44081808c805307d40144103810218c493c80890a960e44a5c910b0206442425a410382060adc2558fce810302040ccc39109fe1022040c0810c4a152c1c890a50dc63c84046c2c1080502061c8854b0c4a52e416584bb0926020497681e5033102062a583910976189422394b924f2106c1628081007e004a040c687003209040f5808d014e046c04042cb8722152c31284472972106c0f2810a858b1a3c612803d11b50b061c8854b2429046e87a811b092612ea159c6270e96535411e82a317d611aa153c1e50b410a1e2a3805280bb0acc14381fb0d56017415382c116160aa452f829302510b0614382b300ba0a9c35581fb05520b041828b2685830aa4512829502510a9e0fd89bf1f720a9a159c287009a17d42f7805d14090aae5048933189a29e2153ca050346266a150cb6513b6313451f4287834a09c2142c61515150a0e9b090e484f3296476b89fa84eb025c54b42718d5601341828287240a27ea136c6a50d7d06de91385810c4643cc71a86db1c9a4b040db8c21269908a63118d01045109a611e8627063647f450982891b4905862c086230b4200348f68161130103ce00e80f284c714bc7ec896684c3116407f42558bee2522127c1f5021e1a42126d15f047a512c0708722834f163c0158241058a079c0ee931c812f0b440718b05049a0b44071898716b6025c2d3869f034e47241279066849b0b440718987012e169c52c824d101a1dfc4fd824f20d9093634f91c90d5d025e16880e3049a09544c38261227a38ac20e8bc9012e07248b28bac84c30b44071898716b6093412a8261227a0b4479086f7045e319c55f830f0eca40445e4426185a2038c12cc5f716d9095616880e317ad093634f82d101c61abc406877f049a2d6c4c38357049f07245e4424d8d3e0b4407186af10061d944fd8bd705360a4c5ed8a591e421bdc117830f157d09264b58b4c8453547ca9e4143970a2e3a073cb85010e2902052c5490c62022c20c8385089d02160a7944b14262fdc13c404d803a2b4c0738229046e02940a18b3b0d2a01344e88a731666039c11486a3168a0a6c30a80852a762ab415c84a903f22c8c883805f11022c5a052c04d045214bc125824d0952449a042c9d102862cec5a285e705361a540268229014a28cc154832b010a12a412589c68287013411480a5016a0bc40fd8b4504962c8c51984f10d2e0cac41989c7224d013659980e7045202944b281c9009a2cec05a81fb2a722d1451984f102860754604404d8392092429e89d104520294026823716890136743877f0099093611484a90212104c92883c081cf039c5a04249865a2b4a121c7851de508e61028db681cf169c00e89d114e6081400e82290826039a115c4130d89021600e87eb06863c6a03fc07f010a535415f917f230e42dc0a78cc0845308ac114801d15a60cac1928a3302e62ab2115c229168e007445180e304d108a61158b47003a08a2119c26701aa03fa115cb47003a07ec4e8822b142e299434f8233168a0e9ca9a8633100653b43a8870c846701745a3422b968e08ac5a2805d83f6007459b805c845727442f881fb003a28cc539869f034508a60d28b3a8433210402941f187a64dfc5be41e990b204942e5807483c31b1c29b87d683a74bc42ba41bb83aa2fba069c00d1371017605a807b003a1e140dd81d301a60cac02e40d3803a034c5298a5b141a24bc10281c903b7075474441d3816a274427c8a0113a206ec00e8e4d06ea160405a807b2052200c40587ad0faa27cc49089a703923f7447589db1362168c03e941e837700743c280b5003a26fc5838a6f060a4922069c5df0bea28ba02ed3ad052606ec7d280d3101a24e402e8a9083772d045e5898909ee4ca2069cf0520de3e9205ad0310169026e425809a816b39340dd81fb0e7a474c069949d0dc2074c99a81e110be) (q (ReplayFast.packedGroup 6 0x1744ed83cf00a2117c3ba81451c8d03160af809300ee0314570415f80ee2d4c03b80ff02be066415f8021050a059440187bd0fb6024c3139187138a04fc165934900a6102c96e8598833306649218aec8333059440180ff00ee0a143ed80932372059440180ff23ca1a4c402882d00a601dc14287d715da00840fc922d056e0a140b288030fb6024c01086ab03ea167c153901308661a9c5c989e3099a391a0afc1651006024c0cf8199127e024c07f8077050a059440187db0b3215ec8dc802103f207d413986a72156057a07fc165100a024c349819f01fe06840d6861b0496390c3fd41ad834201dc5a941a181fe024c0b288030fb601dc13b805d079e19340b28ae1119225b45b2832d101a1dfc40587d509da0724a5e93b306a20d5c22c81ad046503fe02e83cf004207d40fc809302ca200c3ed864d101a1dfc40587d500ee068413b8ae11192276c27a824b16ca335c8b9855308b24b3402981f30ab242748dc86d3039e4d7414780fe8343024c0b288030fb6008457681a10da60c948dc8ab70dee2e5a0d0c09302ca200c0cf807716a606668ec8b8c8027152ca5c8012830f0f247f18e2a818f18c43a586f7047a0a8c1598b69187a105c3208474814b053c0cc408d814a08ec4f0803080ef023402e80770042020435585051fbe031c79082570c6d031e0638631030e095c31a84490c0a19aa0c3d2e10801031e318825308023c84970408d80ba0e141ca802100ee020456890d7011a01f42a3841d030e488c4ff844d03410236029805d06ea0204568816510061eb44208aed00ba0084568837502ca200c3d6805310820234205811101022e3440587d51702244c4b8408d80ba02045c6805302ca200c3de8fa9170101de02e802115a2024c355808d00ee031c1ba829108821b8c7ec4291804218c4568816510061f6c04983390c11031e0639463010207542308505022d031ea8d840280ef020403b90010a3501de04092a916d20e142828076811b2b4415b86a70b0e1a4401086310d5644a4063915f041a02348c340c7804218c4355912900ba2b4415b80af0d4e161c0fa81ed0abe020412580530d8e024c2308505018e19c4a8b93010822074a0f6d17b202506862a392691c6a544c8c08b59081e452480c8685017a07b4180418784761c620bbc53109da068209dc54b26f5038e2928052810f4ad40294021810e008206ac2910669008601080d502ee1aac349805d23f6038c52981a502ca200c405880d23b21f543bf8a25147e020412584550fae04ec30991291255051622d91d10001038e06a8a14804303540438a150042021c4978021028a16442fb805d01c60594406877f10161f54043864d02ee289409dc53d079e1aac0e4886f0542266c1ab835101020a3c14c8337148e29149d9826105b1008604380d523f600842c881a5012604ec3ed8177030e0b44637829e830f021c2c88693030d0b462a692eb021249fa010c08701aa21cc50a8087144a16440bb81a5010e0524212862101aa008402989e100ba4bb438d402190de0594406877f10161f54049864d0a6213ec8b9926526ba07342ba83370aae00820c3d2a105b61f5a09dc80302ca0692075c1651cf9035604380d5049603ac09d89270a860b7451b413b8b22069404380d501d604ec12586d102ca20140bb8693179a014c16e818681d7092c29d85310a7a014c90e8bcd05ba249206ac1a502ca20343bf880b0faa024c2c8808702ee0b9c30d861501d6051406a892b255e21ac9ae84fb205a45cc9328459035a0086010823281ab05dc0d2808705ce051406a80530c3601f451f40d582ca20343bf880b0faa1c7c04982d1060e0352075c59102920b9c1758053034a0594406877f10161f5438f809305a2021c183817701ab289427d917324ca4d740e680d504ce074c4fa81ad0aae03aa175c1a5012605dc1ae8efb2546447450c42e7834a024c0bb901c85cb28e40b342dd810201720c3c1871a2628da12ac13f029e0c5c9ca915082ef403c55181a502ca200c3ed82b701260954369859105ba40e48e6903d0b3209cc2bd86a70d2212641ae817685bb0b3408281a5056e1b4c2c881ff03c640f49b7827284ab1b54369859100ba02040d280870126059440187db0f7a0954084829f0a9a318ca048053256604fc6568512854f16442bd858716de166213bc61b226902161c48581244e188c0fb8ba511624a442d08277010a0e6a11fc081231e35e4017858f054d018e03180d2836f188c8c294ed088a107c0ab823f036e199216dca3f0a7e291a16cc4ed0ae90b5e75c8f8c85ab0b441af8be28023007400888c085a703f492084dd2675003e00788f28597053c11e835b041a183407785871fa50b06084943d22121592110c4890a7210b20d7c1fb17ba0504096419983ea26ca0a0cb0d028207345e84141828205a64e58052828318c48948169161a05041929259158905a604590b5010204242848c36828319345e885310a9e2c34503842512222e7423081a10eee1f441ab8351039e335ca4f828f066215642ab831f01fe22dc010c3cf004104b609687b1176e2f445628b0d19962a7c00e80810a0a00a2096c98d00a62c345e8829d025a2b140a08763153e00740408799173904b64c680530c620ae411e918706a604fc3e29077176d02ce3ac805c811b0cfc123405d803a) (ReplayFast.packedGroup 6 0x7ec01b800702ca201404986930552037455180cd26ce30743fd40dd80ae025c01b81fb0299025e02b800702ca20343bf8051012e00845ad409780422f6c4c38b0512062f2202bc03700ae001c0fd802126d2025c010816510161f544a98ba101ba15d45e4409780ae07d400382b703f2025c3a58078812f008401b805703f64da400381f902ca202c3ea88050d26250452a87fb012e0b340ea895301ce2e145e4857900424da42ba85530d5614146d68249086a10a475982d706c60eb2073c093037e3afa04bc057012e0574081409780ae07ec01086ab174207544a9887c80af00dc0d586ab000e024c02e8581051a0bdc28281d5022d00de01b805d010210940038093079e014404b812100422e444c380570291025e02e8081084a001c04983cf00a200840fd8b91130e015c5e44037804200dc0fd800700ba02040b2880301262e445ed898703362d6c1d4403780ba0204003816510061ef440280930d26092c01b80530d8e025c46e840b01ce040463c841103e1040652983d71491039e4c283d712e5025e010869317b6296463c8986806f0174040824b000e024c00180210a8e2dac5c880e717b629643898ffb0c320dd43564007820207ec00193ad00ba01440038a9b127229bc50685df1f4a0a4c0d18803101a2a743a8877f024230ec1554007820207ec00187851546000c9d680510d560c14a8b8035040a2c1c52d8bcb052613ec83d4003800e00dc09e800300a2008404b80b782922eb427080b68287209c02940b78396052204bc02112ae025c2fb8a7a800f00dc0018021027a09c402886ab0102050c62d880310121ef4377819f000e18cc71580b6833f092c205841d00a6037495d40b7a27a06b2046c05304960374289888516f500de01b94e90c9208f409e888a806f00dc0468003004204f40f985b7016e319c0cf86270b0e4c0c30440b78b0e547c10b8649016d067e319819e806f023409e83430006008463382710d560204080883b01161b8c790863f1c5618dca8f85c701ba00dc0a1855f1ed104060108274811b21440018021027a09c42c3810103ba45ec046844c8203000c09e802118ce0404319863f033f01440108bdb157e2c1489e9045064a1472080c003004204f4428862704e2161c85680b70c1208bca8f84210b8e067c04b8101170a22cc55f419f80422a5a09ec2b7033e000c0db81a100422e84028813d039700845b68a591b222f6a0ccc02114720594406877f10061a4c17287d714aa066452c41ab804209620d0c1b7033e000c35385870d2238ac205848502ca200c3de8021035646b40298951034106ae35385870d2212140b2802104962e140d58e2b0b0e1a9c34885231e424e1c4b7894b209e552a0dbc5870d4e1a44242816510061ef4001802100ba02040db863f1c56402c205824b039506de0018021033e059440486ef0126161c02881cf036e1caa0e7c625033e000c01086ab0abe0374154912903d5072e0d08052836f18cc0d6ca590b862f6a0d2c691216e08340db919e833f161c3538691090a05940018021033e06941258b85035a06aa0dbc20d047a4cfa0d6c5870d4e1a4424b885103ea07e48a341ab90161f5440187bd0042014c06e8511081638ac5e48b6d25a22f6a0d2c8510b0e1a9c12741a181ba14420cfc00310a2189c2c386a70d2212140b2880b0faa200c3de80210d5601740fa910903da092c5c2805301ba14442058e2b22522f2458294bd130d04f60b38003800608a409e81fb00a21aac1548305124504f69b68f210c7e38ac0f2836300ba4c1c00181b703e5015e27686b310161f5438f88030f5a14f401087c3038e177407e95092482211c09e85c10942116402b81ab09160e042ae87c70f0506660108efb06623b5c582416780422f220a2c2a519fd0316010854d021203742af90a303a60fac67d40c180422f2401081cd20da2962028c05d00a2393402889f306ea0e5c12589e509da03044f54059a522489c02c4077828e0172036c1fb13f501464fd8021804201dc02880c50d161244247862700d903160d280c50c360144049816510061f6c15b80ff0b3246e42bd81452382075437e8ea4828b0144062861b0126059440187db01fe16642bd91b9056e48a42978691203a1a9c86940ff8a9a48a4a81406d8b4216dc036810e818b008431380c50c2a178c03b814501fe24f480e852f0c9a1b7c35586e282bf470c80a414580a2153401080c50c9a1aac3718df08047008c02940ff80ee03145ab80210c4e185432680510d56069415f86e3230e21e48998263027e014c0b391552191031603b8ae101fe031403b802116ea2ad4316807700a200845ab8b65034a0afc34e86af10061ef4406815f00a605144b6823d06a5057e2138020828b123c11a40ff818a01dc0288021034a059440587d501fe154c02e8b5716ca157c27094bd0a8a25b408483d502a2508207fc1f502ca20343bf880b0faa0c9402e89db11922d5c5b283cf03f2138493281cd26ba099c19b91650532014c966896d26ce4ddc13087c2818b024c0d24051834a024c0b288030fb6057c13b80ff0042189c028815f02ca200c3de809300ee4d4c55a80c5057e461c09f819f1f5e25b44e282cb27b2014a028c6c902be03fc0b2880d0efe2024377880300ee1a4c9a980c5064a1f5c590853f2432232406a84f50396))))) (q (q (q (ReplayFast.packedGroup 6 0xfd402641eb87c601320eec3f10099016e02d804c83af17b402641d387e601320e7c3b30099072e26f804c838317cc02641bf8bca01320dbc50d0931014e2938052835f14a402941ad8a56014a0d5c52d00a5056e20e805282a7107c029414b8842014a0a4c15b00a503e60a9805281cb125402940d5892e014a063c54900a502262a2805280ff0c9406a407d84521e1203cc01d020100e603c807d0072020400e81010686013425c80f9196d01f601c8081011a14dc029807d002101e60468543013900e604685410121004e8af800f847a3c840bd862d00261d2c19f800f20c60a945f8920105660dfc373858d0c1a4b8420f81491ded003e11e800f00260afc190833d067e1d2c12d803f0072056c03c928f03c6082c49180b680730224009874b00fe07ec0cf86950662052c0d14013847a003c0098a13289600e499789c504d6108c79086a9057249b201cc23d0c5a00e2009c62d00250226007823d0c5a0674009c08116d206ac063826b24b2004c01cc0e51115004e0d3806f0112110c018801301d200e20d5c62d054a46fa0cec1fb033e051630d809c81af05cc1264083858e4d7a007c19d11120ae40d5800f04d208f40fa888903f20ae419081ab029e00c406b862d003a05148bf83bd035a020c03f825e835b0d944154083833a08f4158801d03ea22240fc82b9064206ac0a7803101ae05148bf83bd0a1605ec71f81ad030a0b343308082835b08f40fd81f905720c840d5814f111207d4018819d1df20b84171903f24da0fb404e41ab847a0ae419080d703564984982850509f906ae0fa81f905720c8444489a88347024c0598b090119035e6ff90050366075c06b9062834313549e9415182a2014a001c00305a9067e0018bdc833b000c0d7414180060502096c0030259066e00182c48053000c01441138006044a0ccc0030b11063e001829c82f7000c5f14177800625d20b5c003272505a600192c482cf000c4b44165800623320b0c00306510576001892c82af000c5b9414b800641d20a4c0031ba104f60018a568253000c24e412180060c9a08dc0031765045e0018998820f000c81b4103800628f2080c003116d03e600192b681d7000c48b40e78006244206ec003150d034e0018ade818b000c5b140c1800629b205bc003140d02ce0018b0c8153000c5f2409d80062dda04cc0031589025e0018bb68127000c5e8409180062e72046c003131901de00189e880bb000c4de405180062a7a023c00314c100dea2c80528043123c0294007857e1a42001c03703f6059c0038037000601440108bd71f4a200c02e8b91008e05dc0b4404780422db4010816700ba2e44276824b00a2000c5eb8fa510161f5440187ad0d36011c55f8a55000e00dc582832522e6454c66b81f903ea10d42a9808c80bb000c8e4802100ba02049b281670042001c02e8ba11f220b2401b83d5021201dc36d90a301f20312046d2cd043101de0108bc9000e00dc313929300a644cc125883b008e008452a800300a21a4c5eb8abf16da2c145c88fa5064a13b4401880b0fae1eb43ea8841086a00847848578806f011c0108077006e000c0288bd7152e2afc0f78b0480ef01dc9138037000e011c3558b13171101de01b800700ba015e0428e4c806f011c00386ab006e188402b92270b02034c5f3800d21f2182c0ab85490e764b5a02bc165101a1dfc028802101822c1201bc03700ee015c023800700a200840bd9145033101de355800700b318948944037806e001c35586e3213100de02380030c461604108800703fa01640b0802f005a3dd405c83450152024405c803727560b34a53818e80b3011c4c09227000e10849488ba480af015c0038107002e1534023805d010237bc511405785ba001c3558057033a18842a68093008e000c0288021245604248519039239a00348588a2312fa4efc45292e10cc214840f490b31759015e003854d02ca20243a3809300a2008403b82a906e20174084808121624efc116928503d1011e0038047244e016402980570c46017426a823f21ad0166023800703f60d7402c405780061aac003804703f6489c03180eb10061eb402886c700ae37dc059824b172e291c5cd85df0d3641841958aec80af03ec02b8047000603ac40187ad2739015e28686ab000e011c0fd922700c616043118003012e02340e08056811b02340034097800e025c046c14f0d56001c02381fb244e018c02e805101662e945c680bf0119025e02386ab000e07ec913806300a206442a7854d171a02365238b531b222e6a02bc2b91df2252c98582e324f626d43484047811a011c1548021008e000c35589fd011a015c1b88128808f023402b80071112188404c9039001a45744458a1328960a24140816b1b4a163c0238450811b015c0b9800680af014401080570c4e189431080b680af059440187bd000e01740018021012e027402b854902a600ca02bc0dd00060084003805d02ca200c3de8097013a480c15f805706620c7409f814b011a153491a839902363dba06ec0210006001c02e816510061ef404b950f013b0afc18d833100ad025e3a582bf138a08f403f918700a64dac98f9063027e053c04b8bf10c8242dc46f860d0d1648d4205809c812f002c7e981d1069a4bbc6d2405782ca20343bf802104f22c1201bc0b922ea4ee2003c057012e) (ReplayFast.packedGroup 6 0xc9457540298036000c005800d0122023407e81128037000c0fd819f0122018c34b80030496002c08d862d001a00a4080801b102641040598fd1051648ec04e828700a2056c44681f503f200fa014c0630006007403d83250052034a03dc0630d2e000c125800b0236003440c87df0c5a02740ad81191c560dd402ac05502f5018e001808f000614fc34b800b023600341be80b3064a2074030881b0fbe1dac3d9805502f63c841178063061e0142031c587056e1a9c348846110ed015602a80b68007092c059800300f600340238091016e1a5c14980631c563c840ad822f02e1018e05b8047049602cc001807b0c5605ec03e819f0b16339c08d8063031d01f60488697008e092c315800d17ce416c03e808d09b21ddc1d281e1015d01f65f380b7031e41b203dc15d0252153c03d40038006057405b800d013a02cc0238091011a01cc99c818f20da1ddc0dd8da08007017403d8129013a024429f8003033e05a4048800d08c2058a001c0eb0c52000a03dc06300561b64919400d81a2003430f8046800701ec001836d00ba0352006c07d0139000e2c08003001a217c91e94ed08da028a06ac151041d034603e819c8187186c047c1fb033d01f6047807d0117067c0a0812c8053002c23080290a9e022c45e870902222204217840b02b60dd49f981948053141401440af86ea0462047c07d033e1874023407d811e02a482d850109b201f482d801d231a2cdc108817b1e7602bc1298ef4815f416c0b2407da0b6140426c81fb1626061c00e8b37020201f4108834302f63bbc7ae8205039e0372047c615033e07ec326824e807f04fc07281ad01aa00c201ec13f0aa6021a00bc1d5031e3a82009c9291761003e00781eb041a32f2007c2291985002e0098007801e034415f9187000e03a4021800a800f005c831823d01a24daca6a8331057e461c98f862703f6003c01e82e31fae07449098247000e161c4fe80c2807b4094068401781a2003c00b803d2049002e15f9187047a4dac98f8627015e33041ad800b048e057a01ec2bf230e08f49b58627015e03a4450803d006233040d3800b0d4e069200bc0d1057e461c11e936b0c4e02bc007803f002e00b40a481f7011e02ac12f41f783f6067c007812c807f08f4007803f034e2da452e403f857e535417181a5007e3302068c1f722be512c007823d0c4e02bc0688723007e069c5b48c2100623ef48c341f7a2be512c989906282eb023419680b282af05d4920414b939e469208cc28702b6111a082c15b1c5503be15c8b092306377a060ccb700b602da05fce9d196e208c09781191b81019e3e4816a80bb031c2a6809109121a5c05980930a9e027402e86c70a5e02dc033819f017e07ec9a08046817f187c0fd804680cf0244230881480bb1b74001809900370c9405940118006188c015400380c6006c460825900ce0cac02e80630036030401581f7029622c4166801102da000a033c0b304b2018c054829701de019c04885330d2e1b1c4e34063801e052c031802a80370afc00d831d066203bc03380910a661a5c363824104b1006e0778067012214cc34b86c7001e052c0158259029e0414017801b003a2aa408b80b30656271c50293e5017e055a082c14f02962e9401540678a9a052c01581fd15fa05bc084838f03ee2ee2015c02b01de1b1c033825b04b2067c30e869501660cac9f280b6805700ac00d8017002a006400786dd0c42041401f916f0066045c154867b043232cc6de92e3024a383a120c0a9106602ca015c067001e222412080ef005607fa120c00f0dba00cc3638621022e019c12d8259033e187434a92b922ba0cc49ff80b283cf0cac059402b805600bc2c7826080cf003c033824102f6079c0ff424194a21b8c007895680cf189403341e78c4a09a404880ef0d8e2944371814b04b2067c30e8695003200ac01781e7048222942c1813f0816095413187bf06561f74963805c84d3189407782190cf609a4040928084d3020452886250dc6052c06f80091e4238ac120841b0de61a1c34788172511096e12d824a80df01bc0d64267818e00ca12dc00f018a0edc12d42638a663f1a130c03104823dcc307846d1f0100ce07c82b900660c8212fcf812425096e07c80211672153407c80e503ce231c9df4259801e011a0a9c29706420c741178331270903be07c80ee82971e1c05740ef9112031c077815304b206b42398a8481df031c07281e70fce3084018934d006d0396072814b0359020e915854d01f200840d681e71672052c3a9400fa312496400780f9047a161c31390b70c1e3e041b7932302e5003e00981fb033e003c04e861b02f6024c07580a904b627f4041883d0fe5020e11e80830c4e196c1c18633051603bc46f400f94a2003c371425b815211ec049425981f2031c0d7425781d231da007c83b0a9e1b84007831e84a70814028424f808e1864054424d99f60fdc63d424984923ad475e81eb190d092612481f3041a3232124cc8503da3ada071c08901c508fe1cc81fe8477075c05b4235816a27ea119c021011212da116c22d134a2a642f38a92845b08b42ed85d5152908b650285cf134508a60f98f4a836b06d489b42198126155404b40c58a6214d40624211816a02da026c3d1009908361ed804c84170f6402641f387ba01320f8c3e1009907be1f4804c83db)) (q (ReplayFast.packedGroup 6 0x532c87a8897219a064c05d8d251d9e484a015c001002e0adc19886a505f6000406c80258002007415b86a5015a3f149eb802503b1005e000803d002e02d4a4283310056016c0fd8fc5055201a449187850d4648fc5d5857f03fa1b640f182cf0e7205b4866402b802e07ec0008017016a00f4a4282a918ca00ac6534017800200f463385f9290a242c01f8051002e179c63586cd009a2c2c02acccb158501466e382cf057a047470f8125198500fe01e890b290a17e419880fb007e01440849511121e13748db87ab0f6a1d7c3908055009a29bc0e68ea514c613242da404d800200f4633804d2909015608a8e071c3e04dc09c81cd044a2aac184815480a300f42fc900d00a201540e3925c80ab000401e890b18ce521400b85e718d61b34a8881d50dda50b2028c001007a403463394850bf2071c92e804d802e179c63586cd153900fe01e94852a3e47bc491403d80020cc44a5915d1df20ae4444800f01d2547c0f28043006200fc8d284ff18e203e40c181850cf6011c0509007012a0914aa886df0d6a44c4724926d06e600f41168456807b19ec9c7803d00463872023c00f11122fe4726403f80023be4021833122ba07944a580e9001e222401f8bf91c724e9c362403f8662552c8ae403d806a088c704403b9e4e07bc7964039859e1e2c1a0402b852a437a011c9eb0aaa27ca007c0010826008c015800f1e8900ae00084130056003c0008413004632ea015c0010826008c0f581ed1e7d00a60be81d4804703cc00082b91df2010c00e918d1112008c35183cb289202ac09a8ca0804744c43b78817271202ec67588868037000ca8893e9096d000e00086db0d7a15340ea86a50d46000c2048ced096602ec08f84fc802f319c2ea94848023138c2aa8ec0801723ec00040099efe3e540f88cf2800708ac000c00303f6000c0048001028e05bc18289c1002d00260008003028e00ea003c06b00dd000e0498009011a05d401c819f000e027430d8001012e02cc34a8011008e002c08d80991026400ca6e80890042000c01184b501f6068401e8dde800702cc003809d033e186c004808d012600e40ba86950022011c005811b0132000404b881320065374010837500060e1c1cc818f2112040440c87df01d6405402a4011848a002400380288013024c059802b01320c9408d8001033e001c04e861b012e03ac00186950a76476440c87d10fbe0024080801109c64f4c8cc8553004200dc91a806701fd00460e680b2801300ac08d80b3033e02641928007013a186c29d80b3033e1a540bc40038006002c028801a8007002410c8007018a1b1c001819f0d2a040c00e803f033205743fd80970f72123400884ce80130024000800b00420224003801d28620a0c25a90590d51006e08d8079000e067c34a81450345002600e8079068603cc06040078002002410c867b000e020400e819a8023072c0494009800202042a580210012002c00e918d239a0a0c9b086a9257245744458a1302b10026000808100f2152c00186250022002480c80df0dd23d82003c001010248ac084866d01e60b3a001c01b000600040268007003601340008003245607d422e810f00b23e441cc8387202a0c1202cc00300a30004084922b03ea043c284943c809b000c0158099033e05ec2be80030056046c059804702d60c940a081670196027200dc04d02f6006c04b404d8002000c12280079f12001c079403f800200ee0798f88800f00ac0008081058640e43538006803700040018109033e18740158121048a046c2be81cf010240e400386872a660dd40b3909a800700ec0058099003602740468001033e1a5401d800b02c200e408d80c31026400c40c87df01d6025c0d1809302025374001817b02d646e2001c6a700420adc45a8691130615ec08580028077006c014c08d008e027403980b3033e1a540c7802918520a4c05b402980021b1c0448021180e06ea00dc0390116057400d8029008e0004040819f016602a414b81bf1b860d3c026877f074100a6045815d0002020401c819f0052011c01d817b039e4b1c03b403b833e187434a8e2b0816056c10c88d9091a025a00dc08b0076006a014c7dd007e057401c819f0d2a4754023401b80020204014804d0036022c0ae8039033e1a5409e80510fbe1f6c40c87f30d8e02cc0bb80a9008e056c87f8c8e80a304f42cf819e807f000404086c7020a05da014c029011600ee000808100f20cc4315800122ba4ae4767813a805302a4045801b008e04f40ae8039033e02cc7d692070fe5006e0cf8001010208ea00bc509002d0026004854b0042056c01d801182b6003601080e2800f00040a3808100220f541684003a72e008a000c00301520244000808d01661a5c00080390006003419680fd0036001c1548117005202dc63980c9059a3002014c331129604fc000803902ae025a00dc00d02363ebc3bb80b7053623f2000c029007e02cc0068003012202740008047052e079c29f869700ba004408d806110361dfc3ab87b31e6e070c1288071032e03ec90d8096800302cc005809902360c94030877f00fe2074377853f0d2e039c05b810700361dd474391a10cba116c000877303f618f446a819e807f000c02c4029800602a200dc5e7011d000e001800b013200a400d800303f6067c005811b016602440a08461013a) (q (ReplayFast.packedGroup 6 0x2d204fc0170db61b64035857f220205b45d282cd013e4aca05ac14d260e2f6a059c4ef183502be03b803d0142075412581c3171a1a5c57f80af1522294c3a18bcf0c324e0c24086c702862af2057c32b14a502b65768743132102ae01e80770552028400780cd0156026478d81dd1e2d02ae6588f1f03da3c8a045c089096e4f340bf808a815349ec0da40658c3207147d7806481470734605407d818e01f204bc12723a500be86090a0801300bc004809712150286a2590be813f03dc804403f807e25c2017c09f005e074c1058cc8813f33347ad81f11ec900be66781f31eb9006601780270032160a04ed1cf14fd02662fc84ef121d0026004809919c6082c67b409983a607cc7c240978aaa007204ac35509624f0c502409380060f3486c84910969000611b8000812302d4000408f898a0002046c2030001022e16f800081130e8c000407f8e7e000203ed551000101eea0a800080f340bc0004077a1860002039c6bd000101c635c800080df1adc000406d8d4a0002035c6a3000101a627f800080cf1b8400040638d760002030c03d231901660008089004212d41c388fb0b0a546c006404b80b200ce00084ff00a5008e019804b00462792025c001002e13140014023804624844df89f3039a00f44d382d313d5008e00080330a9e276c01186170c3608d45024023806615344f289f30d2e14bc4df81cd007a269c24089b100460cac0b9899a804727cc019854d13ca1a5c06384ef0d8e153c4ed8023044100ce00089bf13e6073401989fb016a2814025899b06563cdc30c877700c20ffc4f2824b09de409c1d24061800226fc4f981cd006627ec05a8a050096266c79b87770c320cac15480cd1242075429e8c091099012e0368033937e27cc0e6803d134e1a5403089db00a2092c01980630096120492c89b080c70004019806113b618c44f9805113ca13bc12589bf039a24848e281d501fa018c03391a31409019e34a81cd007a185484480ef2909018e0008017181e1aec7ec4033800201844ed805104961a542c889bf13e6073401e89a71336187424089b1280e281406682a91e6e1ddc13286c7181600cc0ea4061937e27cc29d803d134e1a540e6861b090226c421280610c4e035a030c001137e27cc0e6899b065601843708a05019a0aa423d8f370eee30648ec4061937e266c19589f30a7600f44d38695039a186c24089b1057246948d38a05019a0aa423d8f370eee1df48ec87d5180a45cc2bb84c113d501661198055859a005a029c0010826005a028c001002e0204209404b8002187430a899b2aa22812021c0430cae2d5c6658ab4808701545da401d8002012c05a8bc9003a075c4f9401d803a003c02e89f30bf2010a025cbcf003a003c02e89f30bf20704021c05b19a500fe01e8a8115da2e340e48b8103aa04546658ab7002e46348be89e51bda37e41128c56807b000418180168077298c08a8ab88073373c1138c46806b03e418e40178002005c2418001002e007413686d9206200d40f180ad27ae401c8f58043056e1a9401c80f5241e00c201cc001002e007413686d9206200d40f180ad27ae401c8f58043056e03b40af40358002005c15b86a505fa0be40de90f52049005e0008017007600f401a9035254a0d241a19017037206cc44588430046280435186bf0db6014c0d7868b0c0a351201ac03d2596005c0708922802f005c01c80352a22384a01ac035007649dc5d84035802e00e40008017007a4b2c01a80510d9a281479995111c26145c4ce81cd1d3a3f5c78586591e5900ee00b803f00ba169c01e821d006a019c00b8cb70b4e012c3a6803a8097005c02c8cb6807f00042d3803d002e018c025904b007e192c509847308e212fa01fc03d0b4e087401a8017007e03c4033403f8002169c031804b007e546c01e801700c246f49528e691e563cc428781ab035e1a1c360406180c6012c01f803d0b4e087401a801700c216ac0348f2f1c2613047984069807a087401a951b14260d241e681b906d606ac7a9804d809a00aa030ce211eaa13047a8403f807a169c10e8035002e538495280f1007d012e01e85a7043a012c55280608097018c01e85a7043a005c034804b0c9602ec2398471023e5394798404b806a169c025406980de00f42d3807080c700f42d3821d00d2018c035806f00e3284c325406f800200f48da868500de1814445834280df000405a86e113e2139487c406b806a169c00b806b0097193402580512a360ff47958f2703523cb2035c5a7002e192c238804a80c7000401e80172096192c5d48a1308e6018a034caa5007a169c10e806080c73cc468d8f2e80c300d400b806100c6019e79a85ab1e65018e01a80630b563a947a58dff0cd2248c84f8f1280c73d5c7538cc51bfe0894334809f140901860e18b430b5630ba01fc03510623d0c2608e14807b000401e805d017200fca5383431df20ae48d5814b0292010c07c810d09fe0ee202ec00f0685016679481f31e5900f605c803c80a30804174403f817200fc028803da94e00f201fc023007d014681a827b124501360118205002500fe05c80bd226e529c05c80171e620d0c0a58842807b005c05f402b97762a42012cb71040a29fa00bc0010662005c35282b72062007417c82fb004a00ac7ed8213042a13fc13692850db21b6c9eb81d90086) (ReplayFast.packedGroup 6 0x1edc34181550762134a013c03d0f0a001c01e801b14de00340118343004e008463580550471009e01e8a6f0046009c58385db040a090a013c023007a00240fd8b050bce373ca8880ce804300f42f381fb18cd006e01e800d00362af42fc832500462a445d4829b1a11006e00d803d003b000c5c08ab719962a0200dc1cd007a0034277801b236e008c3da877f0e42117c01d81368037000c2778697039a092c01e800d00462a2455c829b2a761b2419286150086416c5d6400d801a00f40308a05002a0016002887e802b015442c400d807a28141a18011002a049c58592a7007a00441a1800d00aa36a2006c1cd179d001e06682a9006600340038bdb001a281401e82a90baa007415c91a5004e006c535811515e1006e001824b140a0aa45e781cd14be2f84098800918150036003801b0552008c58280cd0019006e1548007019a000c00d80211721006e001824b007a008452c8a970c320cac00d8bac8043008c006c5e70065001e00680210552008c06680068043000c01e802115da2bc424384dd14de22b435081150056486c3d587b50f6e1c8426881370aa62bfca8b8ffd006e497c02b402b8006092a010c021001a0aa401e80cd005600e45068a4918ca342450a403980060d0c30c803900aa30046dc890f090e13741258ca480730d0c48580551b7100ae0018017004e4d1c0158b81007201944b986970572271c0a9853301f100e602a8c008057000c30c8023002e009c08a8a8100562a6c2ed803380aa36fa015c00309ba00241258a9101462152013c0551b25008600182a9007a1b541958023148e03349a3900f1492137490d8061002e1ed46fd8e110e42089409c401b822a121c26e8ca5180a5444600400d807a003400e801b06622814154802103aa1bb402a8fee8043222472682090735006e006801d00c2281400d82a9014224743768e4d0726021200ec3430022006e50282a9002b015401c8db8801b00f4007805d140a016c0068011a8b62c2a006c055188d001e02d81c11969000e00a800300f2014a001c053001a006c003801500d2000c03984b522d612dc036838719da02c405d8a130b06095c034801500e601b4509894b000d0036008800d2a36014c034840680230074008802108de009ca8b8248804f01a496d4021800e0ae49a6401d8106001a00dc0150d0e00cc0394007807a001c008c03300a601bc71381d4800f009c0298069003a0d0c7558007003a242c2aa804a800f014c1a1801d00d20044119951100a2020448580210006001c2718ec11c760734160804e8023014c034801d06863aac029806900360074040890b09c6004471d81cd009e00ac160405180d23aaa015c891112500762fc8ba9003a009e33d804a803b005402980790066006c0288abd0d920d0c15780590126123405882c11522432415a8015003a2a440a380790102506c5e48bcb16ca027c71640158052014c20380530db600a400a809324f610240438055096d0056029814700ce1b640158027002a47ac0ff402b80121b6c015802900e236ec03f82bb0d22021c02a84bc810f00f4014801b095a13f203fc053028e1b6c014823f17e901c602983bf0db600a40fa810f229901be2038387001249ec1e64017a2fa005a031c21f002d00c60388016805701bc00b402980c6005a004c0170062002403184d503860754a5380871ffe00a436e852f0a9a153c06381810cde00f4050894b201e1b1c51c808d00fe1f5c01584890eee17e404a8ad9102a2bda046c6950d2e2e42015c6c7147201fc91b8489241600ac021812a805300f4014407f95da02b49c14029a94e4b2c014407790b207a4092822701b500a60298017001201ac2c385c918fa018c0ea86df0b8a17ec85294a7010e023404783fd077e00a410781af036e01fa014d0bd0142529c7ff8029061a01da046c01700c601ac44586df0b0e17f42e2408783aa021c01e817281170624186818d2749021e00b8009011e005c004806303aa01ac93d803d014220ec044825d01161584018903f010e161c6f886270c1e1a440c5951f27d201de03b87ef0045022e00b800903aa01ac93d803d0142018c41d8089006240fc043864d19d218b4337818b018e2724953905d036201dc1f6808b0fe23d9c7b18f5903be3342045cd9d16c902261648016810f01ac0438369106e49b2043cf81018e37c203bc44907da0272018c009007a0232004c017059a01ac01e94a7001207d410b85870b9207e401883bf00a500c6004806b00e607542c381f503f6225c36d91130e6e00c402980f7040e47da004c03d00ee0754084806b00e601dc050927b2176021c0ea827d0db6022404587cb01020e7c1e285830011021e1198029010d027e298853516c900be0ea86db005d01de01180b315da01ac03980ab03aa225c04f80af00ee529c156803d016a2c2c0508295017a13bc05b8c671e3102f614a85e71e46135c57840b5a94e0ab40508a1f144213bc2f380b718ca3daa059c06b00e602ac0ea8897013e01dc12581c30166008c523832b20da1ddc5c88b9b145a179c90340b3815607540578077294e0ab401e824b038602d405940b7a31a011205ac023201e46342778044816701ac0398897013e01dc05a80b70d2e03340599382816f13bc52f86150caa0dc479140b58d2e01dc3a183570eee02cc3eb93590c32)))) (q (q (ReplayFast.packedGroup 5 0x153c7ea891d28a63e0409780210499009e00380fb007a004401380210bb60aa46328c6b052a00246214027800e00f400880fb07de002401786030ac201dc657401f804600f400f811f0172049c7ea87ee803f001c014801f005e15843b6401f99a60494714400f8046001c007829b004e007c07d802f00661fbc004803d0076176c635803903a900ee85e80748073022407d8033005e002401e91a5006a01dc0548c91009a32ca019c03d014100be004803d0f09007e0078027001a1a5c01e800701f600bc0198343003e000c14d803d188646f40c880c70a9e17e404c86c7013a073432b8e99065600846324033804e001c01e80fb057200ca017c00f0536009c003800d01fa00f407d8089005e00ce03091a5147500be1a1900d1d2204bc65440278ac2006401e8007012e049c00680fd000a403408f80288033001c07d82a923760014158802f210a00841f7400f807a009c007801100321584017c03d000e03ec154834323760ac484280299906048c0978c60803300f400883430032007e3f7803d000e40cc08f8cc7190612bc113812318c1006601e801106860024020400f8006001c07d8027007a003c15c8061234a0014017800924f602849858019003e053c0148031008e294481f92f6805f001c07d8061007a0ae48d280051475009e003800d01fa262a002c03d00090036001800d03f62bb401e824b171a073400d8b9b15022e4434a8615090208c200dc003007d003600180ad055200f400380fb003600c4344800d217a15440998e02801b000c5c6803d000e03ec27e800d234a243a00dc00315da2e340e680ad055200f400380fb003613540998e0300e600bc63f401b800602b41548aed171a073401e800701f6006c15c80611112469403a8c430aa20754a53927b0116028498580290412222c85d8035029e060452886df004617fc64e8d9d00c60fb200dc003049602b41548aed007a243c1a191e5141e3c6460b8fd11d2200a43098a431f96075200ac00315da1374578400d800e03ec27e8f8f295a3aaa003c015000e07ec5e48b0500460034003801b0072005413f85db007a07340b981d5004d005600180230072006c00680070c2a00ec01e800f057200545838b970066017c98581d5014a2dc200ac01b00c200ec011800d000e010c92c804b0066158400a404b80062bb42538ae0808700f42f3951703aa3a24019820514dd00ee0068039003600f415c91a500c2008c2f38bcb152229a45d44039800e006c01e82b922e100ce2f381cd004f01546d7401b80a6000c01e801b15da1a5c57f84ef14de2aac36482b5004e01ac5788487236e045435087ab0ebe) (ReplayFast.packedGroup 4 0xc019400b8012008c2ea857d0016007c585807b15e23204570400b8012002c01185d50afa2f3c03d802d175232045b2400b804617542be8695007a07340158ce70016003454e8a5f004e4d4c5ba848120fe0bd456180fb0061002e011803d00f6004c007801d0016005408a8061002e3812009c0130c5a01f4014867b05ea36740128f02802729246408a3e8013001c01e8023153600645eb8b07006a00bc5f0800900f62ec45b88487022a1a8413787ab0f6a1edc3bf84d11796004c0e6807d20da296a01ac019160e00f454d8989038a0b4c5d8400997621354004801909ae2f2a001c00309de003a019c02d09ba2ea2018c0c7057203e49d2402f8c9a0012000c0010009000e00184f28017000c02440098012002a016c003171900a60048666804f002441d402180124cca00fc00315d900660018b96802b000c540401180062e42007c003170100360018b9a8013019c00240078122001600380fb007a001404b8023007a0d0c0308f8f006628ea002c00f000e003407e895b0046004415c8035001e00545788011129604fc00380fb000a00f415c91a500c228ec03b80450386002493d86030062255457c93fb01350046011801f000e03ec01e8011001a03f48068027237a42f408f94ad023a421485080190172029c05d802d006e)) (q (ReplayFast.packedGroup 2 0x1c01e8a9700222c140e282d31759002601e800b00360024537895b15e2545c1694009805e0024005801b007a00340fa821b001e2a7449c862d065a071454480212481003e01185d5040a545c0ed400d8036008c0068fa3125e07141698a48801b006c011803d1272283496393091511002e017800b0007) (q (ReplayFast.packedGroup 1 0x261c0028bad000601ec0068007175a2c1403e8bc9039a0c2a006c00700222db429f803d152e1a5c582802314b24a845e481cd26820c2c1338a548017) (ReplayFast.packedGroup 0 0x1000e00f40048a970016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31580 : (runProg 6 (evenMask 217) (s31580,get4 s31580 0) p31580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h68 h76 h82 h84 h90 h94 h96 h104 h107 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31580 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R (R Z5186 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨(R (R Z1866 u68 68) u104 104),Z6127,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u117 Z2757 117),Z7223,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z288,(R Z4342 u112 112),Z288,Z288⟩,⟨(R u71 Z1169 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,(R (R Z6783 u28 28) u68 68),Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z7412,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R (R Z4692 u63 63) u127 127),Z473,Z473⟩,⟨Z1393,(R Z5638 u96 96),Z1393,Z1393⟩,⟨(R (R Z2289 u107 107) u112 112),Z6885,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3372,(R Z7628 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z682,(R Z5039 u112 112),Z682,Z682⟩,⟨Z1735,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7024,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R (R Z7825 u104 104) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z5244 u96 96),Z976,Z976⟩,⟨(R u117 Z1914 117),Z6615,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7256 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4430 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1207,(R Z5509 u96 96),Z1207,Z1207⟩,⟨Z2159,(R Z6817 u68 68),Z2159,Z2159⟩,⟨(R u57 Z3034 57),(R Z7449 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5670,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2336,Z6905,Z2336,Z2336⟩,⟨Z3439,(R (R Z7725 u104 104) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5095 u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z5796 u107 107) u112 112),Z1757,Z1757⟩,⟨(R u82 Z2596 82),Z7064,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3689,(R Z7852 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4154 u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R Z5270 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,(R Z6735 u68 68),Z1955,Z1955⟩,⟨(R u117 Z2854 117),Z7295,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z334,(R (R Z4512 u63 63) u127 127),Z334,Z334⟩,⟨(R u121 Z1276 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z6845 u28 28) u68 68),Z2196,Z2196⟩,⟨(R Z3120 u122 122),Z7483,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z609,Z4973,Z609,Z609⟩,⟨(R Z1600 u96 96),(R (R Z5701 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2367 62),Z6937,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3506,(R Z7750 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),(R Z5127 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R (R Z5831 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2659,(R Z7128 u28 28),Z2659,Z2659⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4211,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5312 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6755 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2908,(R Z7341 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1373,Z1373⟩,⟨Z2248,(R Z6865 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3301 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z649,(R Z4995 u112 112),Z649,Z649⟩,⟨(R u65 Z1689 65),(R Z5733 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6980 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3579,(R Z7780 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z827 1),(R Z5151 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,(R (R Z5867 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2676,(R Z7168 u116 116),Z2676,Z2676⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5211,Z940,Z940⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6305,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7238 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨(R u71 Z1175 71),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z6789 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7421 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4708 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1458,(R Z5650 u96 96),Z1458,Z1458⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6890,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3378,(R Z7683 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z689,(R (R Z5050 u63 63) u127 127),Z689,Z689⟩,⟨Z1741,(R Z5771 u112 112),Z1741,Z1741⟩,⟨(R u121 Z2547 121),(R Z7032 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7830 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4074,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u18 18) u28 28),Z5248,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1927,(R Z6713 u68 68),Z1927,Z1927⟩,⟨(R u126 Z2809 126),(R Z7263 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4466 u63 63) u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5519 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2164,(R Z6830 u68 68),Z2164,Z2164⟩,⟨(R (R Z3069 u107 107) u127 127),Z7453,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u12 Z551 12),Z4931,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 Z1510 62),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2345 u125 125),(R Z6912 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,(R Z7734 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),(R Z5103 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),Z1761,Z1761⟩,⟨Z2619,Z7073,Z2619,Z2619⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u18 18),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R Z1972 u104 104),(R Z6741 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2864 117),Z7320,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4549 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5588 u96 96),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2206,(R Z6849 u68 68),Z2206,Z2206⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z626,(R Z4980 u96 96),Z626,Z626⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5708 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2384 126),Z6959,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,(R Z7755 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z774,(R Z5132 u84 84),Z774,Z774⟩,⟨(R Z1815 u107 107),(R (R (R Z5842 u63 63) u112 112) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2663 u116 116),Z7137,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4228 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5437 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z6760 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7353 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4645 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R Z5614 u96 96),Z1377,Z1377⟩,⟨(R u12 Z2252 12),(R (R Z6869 u68 68) u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3326,(R Z7596 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z653,(R Z5005 u112 112),Z653,Z653⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6992 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3594,Z7791,Z3594,Z3594⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5163 u84 84) u107 107),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1831,Z6031,Z1831,Z1831⟩,⟨Z2680,Z7184,Z2680,Z2680⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z5229,Z954,Z954⟩,⟨(R Z1895 u53 53),(R Z6411 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7246 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z296,(R (R Z4368 u63 63) u127 127),Z296,Z296⟩,⟨Z1191,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1191,Z1191⟩,⟨(R u121 Z2117 121),(R Z6807 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7435,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4729 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1470,(R Z5656 u112 112),Z1470,Z1470⟩,⟨Z2316,Z6894,Z2316,Z2316⟩,⟨Z3385,(R Z7694 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z701 u94 94),(R Z5063 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1749,(R (R Z5778 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,⟨Z3658,Z7837,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z5255,Z1044,Z1044⟩,⟨Z1934,(R (R Z6721 u28 28) u68 68),Z1934,Z1934⟩,⟨(R u126 Z2818 126),(R Z7273 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4478 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5533 u107 107),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2177,(R Z6835 u68 68),Z2177,Z2177⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7459 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4953 u96 96),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1553,(R Z5691 u112 112),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6920,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z7738 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1765,Z1765⟩,⟨Z2634,Z7096,Z2634,Z2634⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u18 18),(R Z5296 u112 112),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z1976 u104 104),(R Z6745 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2885,Z7326,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4587 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R Z5596 u96 96),Z1341,Z1341⟩,⟨Z2212,(R Z6853 u68 68),Z2212,Z2212⟩,⟨(R u62 Z3191 62),(R Z7578 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z632,(R (R Z4984 u96 96) u112 112),Z632,Z632⟩,⟨(R (R Z1629 u28 28) u64 64),Z5714,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2396 u112 112),Z6965,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3528,(R Z7765 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1819,(R (R (R Z5852 u63 63) u112 112) u127 127),Z1819,Z1819⟩,⟨Z2668,Z7146,Z2668,Z2668⟩,Z3759⟩⟩,⟨⟨⟨Z247,(R (R Z4251 u63 63) u127 127),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5445 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z6770 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2938 57),Z7364,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4652 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z1385,Z1385⟩,⟨Z2256,(R (R Z6874 u68 68) u104 104),Z2256,Z2256⟩,⟨Z3337,Z7602,Z3337,Z3337⟩⟩,⟨⟨Z663,(R (R Z5020 u63 63) u127 127),Z663,Z663⟩,⟨(R u65 Z1704 65),(R (R Z5746 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,⟨Z3611,(R Z7801 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5176 u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z6051,Z1835,Z1835⟩,⟨Z2684,(R Z7192 u28 28),Z2684,Z2684⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5236 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,(R Z6515 u104 104),Z1902,Z1902⟩,⟨(R u62 Z2787 62),(R (R Z7252 u28 28) u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4419 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1199,Z5500,Z1199,Z1199⟩,⟨(R Z2131 u107 107),(R (R Z6813 u68 68) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3018,(R Z7442 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4908 u84 84) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1490,(R Z5663 u107 107),Z1490,Z1490⟩,⟨Z2326,Z6898,Z2326,Z2326⟩,⟨Z3425,Z7701,Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨Z1753,Z5786,Z1753,Z1753⟩,⟨(R Z2582 u18 18),Z7047,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3670,(R Z7845 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4138 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,Z5262,Z1054,Z1054⟩,⟨Z1945,(R Z6728 u68 68),Z1945,Z1945⟩,⟨(R (R Z2849 u53 53) u63 63),(R (R Z7285 u104 104) u116 116),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4496,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2186 u122 122),(R (R Z6840 u28 28) u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3107,Z7475,Z3107,Z3107⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4965 u63 63) u127 127),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1574,Z5696,Z1574,Z1574⟩,⟨(R u62 Z2360 62),Z6928,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,(R (R Z7743 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5121 u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R Z5817 u112 112),Z1790,Z1790⟩,⟨Z2655,Z7119,Z2655,Z2655⟩,Z3719⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u82 Z1109 82),(R (R Z5302 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u7 Z1986 7),(R Z6751 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,Z7334,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),(R Z4598 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R Z5601 u96 96) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,(R (R Z6858 u68 68) u104 104),Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z7588 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z641,(R Z4989 u96 96),Z641,Z641⟩,⟨Z1659,(R Z5725 u112 112),Z1659,Z1659⟩,⟨Z2405,(R Z6972 u28 28),Z2405,Z2405⟩,⟨Z3545,Z7773,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5142 u84 84),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1823,Z5860,Z1823,Z1823⟩,⟨Z2672,(R Z7158 u104 104),Z2672,Z2672⟩,Z3775⟩⟩,⟨⟨⟨Z270,Z4322,Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5457 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,(R Z6776 u68 68),Z2042,Z2042⟩,⟨(R u57 Z2942 57),(R (R Z7390 u104 104) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z436,Z4684,Z436,Z436⟩,⟨Z1389,(R (R Z5633 u96 96) u112 112),Z1389,Z1389⟩,⟨(R u12 Z2260 12),(R (R Z6879 u68 68) u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3352,Z7619,Z3352,Z3352⟩⟩,⟨⟨Z677,Z5034,Z677,Z677⟩,⟨Z1724,(R (R Z5754 u107 107) u112 112),Z1724,Z1724⟩,⟨(R Z2480 u64 64),(R Z7020 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3616,(R Z7818 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5181 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1842,Z6087,Z1842,Z1842⟩,⟨(R u117 Z2746 117),(R Z7200 u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R Z5190 u84 84),Z924,Z924⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6183,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u117 Z2758 117),Z7224,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z289,(R Z4343 u112 112),Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R Z5474 u107 107) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,(R Z6784 u68 68),Z2055,Z2055⟩,⟨(R u57 Z2948 57),(R Z7413 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4700,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),(R Z5640 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6886,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3373,(R Z7630 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z683,(R Z5040 u112 112),Z683,Z683⟩,⟨Z1736,(R (R Z5767 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u121 Z2541 121),(R Z7025 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7826 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4052 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z977,(R Z5245 u96 96),Z977,Z977⟩,⟨Z1919,(R Z6635 u104 104),Z1919,Z1919⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7258,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4434 u96 96) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R Z5510 u96 96),Z1212,Z1212⟩,⟨Z2160,(R Z6822 u68 68),Z2160,Z2160⟩,⟨(R u121 Z3046 121),(R Z7450 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4925,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1499 u125 125),(R (R Z5671 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,(R Z6907 u28 28),Z2339,Z2339⟩,⟨Z3443,(R Z7728 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5797 u107 107) u112 112),Z1758,Z1758⟩,⟨(R u82 Z2605 82),Z7069,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3690⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4162 u84 84) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1070,Z5274,Z1070,Z1070⟩,⟨Z1957,(R Z6737 u68 68),Z1957,Z1957⟩,⟨(R u117 Z2855 117),Z7298,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4523,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R Z5585 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2198,Z2198⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7484 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z615,Z4977,Z615,Z615⟩,⟨(R (R Z1601 u96 96) u127 127),Z5705,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2368 62),Z6940,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3508,(R Z7751 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z758,(R Z5128 u84 84),Z758,Z758⟩,⟨Z1803,(R (R Z5836 u63 63) u127 127),Z1803,Z1803⟩,⟨(R Z2660 u116 116),(R (R Z7132 u28 28) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4215,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6757 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2913,Z7342,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R (R Z5608 u96 96) u107 107),Z1374,Z1374⟩,⟨(R u12 Z2249 12),(R Z6866 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u127 127),(R Z7593 u28 28),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨Z650,Z5000,Z650,Z650⟩,⟨(R u65 Z1692 65),(R Z5736 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6987 u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3589,Z7784,Z3589,Z3589⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5152 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1828,(R (R Z5868 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2677,Z7175,Z2677,Z2677⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,(R Z5215 u112 112),Z941,Z941⟩,⟨Z1871,Z6307,Z1871,Z1871⟩,⟨(R (R u117 Z2767 117) u125 125),Z7239,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z293,Z4359,Z293,Z293⟩,⟨Z1182,Z5482,Z1182,Z1182⟩,⟨(R u57 Z2091 57),(R Z6790 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2961 121),Z7425,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4724,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1459,(R (R (R Z5651 u63 63) u96 96) u127 127),Z1459,Z1459⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6891 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3380,(R Z7688 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z691,(R (R Z5055 u63 63) u127 127),Z691,Z691⟩,⟨Z1743,(R Z5772 u112 112),Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z7033,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7831,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4086 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5251 u112 112),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1928,(R Z6714 u68 68),Z1928,Z1928⟩,⟨(R u126 Z2812 126),Z7266,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4467 u63 63) u96 96) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5520 u63 63) u96 96) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2166,(R Z6832 u68 68),Z2166,Z2166⟩,⟨Z3071,(R Z7456 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z553 12),Z4934,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1515 62),(R (R Z5686 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2346 u125 125),Z6914,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3449,(R Z7735 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R Z5104 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R Z5805 u107 107),Z1762,Z1762⟩,⟨Z2620,Z7076,Z2620,Z2620⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u18 18),(R (R Z5291 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z1973 u104 104),(R Z6742 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2876 u127 127),(R Z7322 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4551 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5589 u96 96) u107 107),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2207,(R Z6850 u68 68),Z2207,Z2207⟩,⟨(R u62 Z3181 62),Z7569,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z628,(R Z4981 u96 96),Z628,Z628⟩,⟨(R Z1605 u127 127),(R Z5710 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2391 126),Z6960,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z775 12),(R Z5133 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1816 u107 107),(R (R (R Z5846 u63 63) u112 112) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2664 u116 116),Z7141,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4241,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5440 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z6761 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u104 104),(R Z7356 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4646 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5615 u96 96),Z1378,Z1378⟩,⟨Z2253,(R Z6870 u68 68),Z2253,Z2253⟩,⟨Z3328,Z7598,Z3328,Z3328⟩⟩,⟨⟨Z654,Z5006,Z654,Z654⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z6995 u28 28),Z2459,Z2459⟩,⟨Z3596,(R Z7792 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z6035,Z1832,Z1832⟩,⟨Z2681,Z7185,Z2681,Z2681⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z5233,Z958,Z958⟩,⟨(R Z1897 u53 53),(R Z6493 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2772,(R Z7248 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z298,(R Z4372 u96 96),Z298,Z298⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7439 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4730 u63 63) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1471,Z5657,Z1471,Z1471⟩,⟨Z2318,Z6895,Z2318,Z2318⟩,⟨Z3386,(R (R Z7695 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5064 u84 84) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1750,Z5780,Z1750,Z1750⟩,⟨Z2566,Z7042,Z2566,Z2566⟩,⟨Z3661,(R Z7838 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R Z4132 u84 84),Z35,Z35⟩,⟨(R Z1046 u53 53),(R (R Z5257 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1935,(R Z6723 u68 68),Z1935,Z1935⟩,⟨Z2825,(R Z7276 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),Z4482,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5537,Z1235,Z1235⟩,⟨Z2180,(R Z6836 u68 68),Z2180,Z2180⟩,⟨(R (R Z3097 u28 28) u64 64),Z7464,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4955,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1554,(R (R (R Z5692 u63 63) u112 112) u127 127),Z1554,Z1554⟩,⟨(R u62 Z2354 62),(R Z6922 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R (R Z7739 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5115 u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,(R Z5814 u107 107),Z1773,Z1773⟩,⟨Z2637,(R Z7097 u28 28),Z2637,Z2637⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1103 82),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1977,(R (R Z6746 u68 68) u116 116),Z1977,Z1977⟩,⟨Z2888,Z7329,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),(R Z4592 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1358,Z1358⟩,⟨Z2213,(R (R Z6854 u68 68) u116 116),Z2213,Z2213⟩,⟨(R u62 Z3192 62),Z7579,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z635,(R Z4985 u96 96),Z635,Z635⟩,⟨(R Z1630 u64 64),(R (R Z5716 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2401,Z6968,Z2401,Z2401⟩,⟨Z3530,(R (R Z7766 u28 28) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5138 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1820,Z5854,Z1820,Z1820⟩,⟨Z2669,(R Z7147 u104 104),Z2669,Z2669⟩,Z3760⟩⟩,⟨⟨⟨Z267,(R (R Z4252 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6772 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z7367,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R (R Z5625 u96 96) u112 112),Z1386,Z1386⟩,⟨(R u12 Z2257 12),(R (R Z6875 u68 68) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3339,(R Z7603 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z667,(R (R (R Z5028 u63 63) u107 107) u127 127),Z667,Z667⟩,⟨Z1706,Z5750,Z1706,Z1706⟩,⟨(R Z2475 u64 64),Z7013,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3613,(R Z7808 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z6067,Z1836,Z1836⟩,⟨Z2685,Z7193,Z2685,Z2685⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5237 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1903 117),Z6519,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2789 62),(R Z7253 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4420 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1200,(R (R Z5502 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2136,(R Z6814 u68 68),Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z7443,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4909 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5665 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2330,(R Z6899 u116 116),Z2330,Z2330⟩,⟨Z3427,(R Z7703 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R (R Z5787 u63 63) u127 127),Z1754,Z1754⟩,⟨(R Z2584 u18 18),Z7049,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3672,(R (R Z7846 u104 104) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4140 u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),Z5265,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1948,(R (R Z6729 u68 68) u116 116),Z1948,Z1948⟩,⟨(R Z2850 u63 63),Z7287,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5565 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2187 u122 122),(R (R Z6841 u28 28) u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3116,Z7476,Z3116,Z3116⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4967,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1579 u63 63),(R (R Z5697 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2362 62),Z6929,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,(R Z7744 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5122 u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z5821 u112 112),Z1791,Z1791⟩,⟨Z2656,Z7124,Z2656,Z2656⟩,Z3733⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4199,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u82 Z1114 82),(R (R Z5306 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1987 7),(R Z6752 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2899 u64 64),(R Z7338 u104 104),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4602 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R Z5603 u96 96),Z1369,Z1369⟩,⟨Z2245,(R Z6859 u68 68),Z2245,Z2245⟩,⟨(R u126 Z3202 126),(R Z7589 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z644,(R (R (R Z4990 u63 63) u96 96) u127 127),Z644,Z644⟩,⟨(R u1 Z1663 1),Z5726,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,Z6975,Z2423,Z2423⟩,⟨Z3547,(R Z7777 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z811,(R (R (R Z5147 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨Z1824,(R (R Z5861 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2673,(R Z7163 u104 104),Z2673,Z2673⟩,Z3776⟩⟩,⟨⟨⟨Z271,Z4330,Z271,Z271⟩,⟨(R u71 Z1163 71),Z5458,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,(R (R Z6777 u68 68) u116 116),Z2044,Z2044⟩,⟨(R u57 Z2943 57),(R Z7391 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨Z1390,(R (R Z5635 u96 96) u112 112),Z1390,Z1390⟩,⟨(R u12 Z2261 12),(R (R Z6881 u68 68) u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3353,(R Z7624 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z678,(R (R Z5035 u63 63) u127 127),Z678,Z678⟩,⟨Z1726,(R Z5755 u107 107),Z1726,Z1726⟩,⟨Z2507,Z7021,Z2507,Z2507⟩,⟨Z3617,Z7820,Z3617,Z3617⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1844,Z6089,Z1844,Z1844⟩,⟨(R u117 Z2748 117),Z7216,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R (R (R Z5191 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨(R (R Z1868 u68 68) u116 116),Z6191,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u117 Z2761 117),(R Z7225 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z290,Z4348,Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5475 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6786 u68 68),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7419,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4704,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5642 u63 63) u96 96) u127 127),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6888,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3375,Z7631,Z3375,Z3375⟩⟩,⟨⟨Z685,(R (R (R Z5041 u63 63) u112 112) u127 127),Z685,Z685⟩,⟨Z1739,(R Z5768 u112 112),Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z7026,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7827,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R (R Z5246 u63 63) u96 96) u127 127),Z980,Z980⟩,⟨Z1924,(R Z6675 u104 104),Z1924,Z1924⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7261,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4440 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R Z5511 u96 96),Z1224,Z1224⟩,⟨Z2162,(R Z6826 u68 68),Z2162,Z2162⟩,⟨(R u121 Z3048 121),(R (R Z7451 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4926,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 Z1504 62),(R (R Z5673 u107 107) u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2342 u125 125),Z6909,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,(R Z7730 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R Z5097 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R (R Z5799 u107 107) u112 112),Z1759,Z1759⟩,⟨(R (R Z2607 u116 116) u122 122),Z7071,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4163 u84 84) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨Z1968,(R (R Z6738 u28 28) u68 68),Z1968,Z1968⟩,⟨Z2857,Z7301,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),Z4524,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R Z5586 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R (R Z6847 u28 28) u68 68),Z2200,Z2200⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7486 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z620,(R (R Z4978 u63 63) u127 127),Z620,Z620⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5706 u63 63) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2380 126),Z6942,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R (R Z7752 u28 28) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5129 u84 84) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1813 u107 107),(R (R Z5837 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2661 u116 116),(R Z7134 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4223,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5431 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6758 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7348 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5610 u96 96) u112 112),Z1375,Z1375⟩,⟨Z2250,(R (R Z6867 u68 68) u116 116),Z2250,Z2250⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z651,(R (R Z5001 u63 63) u127 127),Z651,Z651⟩,⟨(R u65 Z1694 65),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6990 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3591,(R Z7787 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1829,(R (R Z5872 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2678,Z7179,Z2678,Z2678⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R (R Z5221 u63 63) u127 127),Z942,Z942⟩,⟨Z1893,(R Z6331 u104 104),Z1893,Z1893⟩,⟨(R (R u117 Z2769 117) u125 125),Z7244,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4366 u63 63) u127 127),Z294,Z294⟩,⟨Z1183,(R (R Z5487 u63 63) u127 127),Z1183,Z1183⟩,⟨(R u57 Z2095 57),(R (R Z6791 u68 68) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z7431,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4727 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R (R (R Z5652 u63 63) u96 96) u127 127),Z1461,Z1461⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨Z3382,(R (R Z7692 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z693,(R (R Z5056 u63 63) u127 127),Z693,Z693⟩,⟨Z1744,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7035,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3649,(R Z7833 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z996 u18 18) u28 28),Z5252,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1930,(R Z6718 u68 68),Z1930,Z1930⟩,⟨(R u126 Z2813 126),(R Z7267 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4468 u63 63) u96 96) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1232 u96 96),(R (R Z5531 u63 63) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2171,(R Z6833 u68 68),Z2171,Z2171⟩,⟨(R Z3092 u64 64),Z7457,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4935,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 Z1516 62),(R Z5687 u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2347 u125 125),Z6917,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,(R (R Z7736 u28 28) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z5105 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1763,Z1763⟩,⟨Z2623,Z7078,Z2623,Z2623⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4179 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,(R Z5293 u112 112),Z1100,Z1100⟩,⟨(R Z1974 u104 104),(R (R Z6743 u68 68) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2878,Z7323,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R Z4554 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5591 u96 96) u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2209,(R (R Z6851 u68 68) u104 104),Z2209,Z2209⟩,⟨(R u62 Z3182 62),Z7572,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z629,(R (R Z4982 u96 96) u107 107),Z629,Z629⟩,⟨Z1614,Z5711,Z1614,Z1614⟩,⟨(R u126 Z2393 126),(R Z6961 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R (R Z7762 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z777 12),(R Z5135 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1817 u107 107),(R Z5850 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2665,Z7142,Z2665,Z2665⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4243,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5441 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z6762 u68 68) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7358 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4647 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1381,Z1381⟩,⟨Z2254,(R Z6871 u68 68),Z2254,Z2254⟩,⟨Z3333,Z7599,Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R Z5011 u63 63) u127 127),Z657,Z657⟩,⟨(R u65 Z1701 65),(R (R Z5742 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z6997 u28 28),Z2461,Z2461⟩,⟨Z3609,(R Z7794 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6039,Z1833,Z1833⟩,⟨Z2682,Z7189,Z2682,Z2682⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R Z5234 u63 63) u127 127),Z961,Z961⟩,⟨Z1899,(R Z6495 u28 28),Z1899,Z1899⟩,⟨(R u62 Z2783 62),(R Z7250 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4380,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1195,Z5496,Z1195,Z1195⟩,⟨(R u121 Z2126 121),(R Z6809 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7440,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4731 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1472,Z5658,Z1472,Z1472⟩,⟨Z2320,(R Z6896 u104 104),Z2320,Z2320⟩,⟨Z3388,(R Z7696 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5066 u84 84) u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1751,Z5781,Z1751,Z1751⟩,⟨Z2572,(R Z7043 u28 28),Z2572,Z2572⟩,⟨Z3663,(R Z7843 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4135 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u53 53),Z5258,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1936,(R Z6725 u68 68),Z1936,Z1936⟩,⟨(R (R Z2847 u53 53) u63 63),(R Z7278 u104 104),(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4486 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z5541 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),(R (R Z6837 u68 68) u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3103,(R Z7469 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u12 Z564 12),Z4960,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1555,Z5693,Z1555,Z1555⟩,⟨(R u62 Z2356 62),Z6923,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R Z7740 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1787,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1787,Z1787⟩,⟨Z2651,Z7103,Z2651,Z2651⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5300,Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z6748 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2890,Z7332,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4594 u107 107) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z5598 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,(R Z6856 u68 68),Z2242,Z2242⟩,⟨(R u62 Z3193 62),Z7584,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z637,(R Z4986 u96 96),Z637,Z637⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5718 u107 107) u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2402,(R Z6969 u116 116),Z2402,Z2402⟩,⟨Z3531,(R Z7767 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z5139 u84 84) u107 107),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨Z2670,(R Z7153 u104 104),Z2670,Z2670⟩,Z3762⟩⟩,⟨⟨⟨Z268,Z4316,Z268,Z268⟩,⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u104 104),(R Z6773 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2940 57),(R Z7383 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4671 u63 63) u112 112) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1387,Z1387⟩,⟨(R u12 Z2258 12),(R (R (R Z6876 u68 68) u104 104) u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3341,Z7614,Z3341,Z3341⟩⟩,⟨⟨Z675,(R Z5029 u112 112),Z675,Z675⟩,⟨Z1712,(R (R Z5751 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2477 u64 64),Z7016,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3614,(R (R Z7810 u104 104) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5178 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1837,Z6075,Z1837,Z1837⟩,⟨Z2686,Z7198,Z2686,Z2686⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R (R Z5240 u96 96) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1905 117),(R Z6527 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2790 62),(R Z7254 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4422 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,(R (R Z5507 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2145,(R Z6815 u68 68),Z2145,Z2145⟩,⟨(R u57 Z3021 57),(R Z7444 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4914 u84 84) u112 112),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5666,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2332,Z6900,Z2332,Z2332⟩,⟨Z3430,Z7719,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5089 u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5788 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2585 u18 18),(R Z7051 u116 116),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3675,(R (R Z7848 u104 104) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4142 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),Z5266,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,(R Z6731 u68 68),Z1949,Z1949⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7288 u116 116),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4510 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2188 u122 122),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7481 u104 104) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4968,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1590,Z5699,Z1590,Z1590⟩,⟨(R u62 Z2364 62),Z6933,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3503,(R (R Z7746 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5125 u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1792,(R (R (R Z5822 u63 63) u112 112) u127 127),Z1792,Z1792⟩,⟨Z2657,Z7125,Z2657,Z2657⟩,Z3735⟩⟩,⟨⟨⟨Z164,Z4200,Z164,Z164⟩,⟨(R u82 Z1121 82),Z5310,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1990 7),(R Z6753 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2900 u64 64),Z7339,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4604 u107 107),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1370,(R Z5605 u96 96),Z1370,Z1370⟩,⟨(R u12 Z2246 12),(R (R Z6861 u68 68) u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3207 126),(R Z7590 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z646,Z4992,Z646,Z646⟩,⟨(R u1 Z1666 1),(R (R Z5731 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u63 63),Z6978,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3550,Z7778,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5148 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5862 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2674,(R (R Z7165 u104 104) u116 116),Z2674,Z2674⟩,Z3778⟩⟩,⟨⟨⟨Z286,(R Z4334 u107 107),Z286,Z286⟩,⟨(R u71 Z1165 71),Z5459,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,(R Z6780 u68 68),Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R Z7393 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4688,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1391,(R (R Z5636 u96 96) u112 112),Z1391,Z1391⟩,⟨(R u12 Z2262 12),(R (R Z6883 u68 68) u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3357,(R Z7626 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z679,(R Z5036 u112 112),Z679,Z679⟩,⟨Z1729,(R Z5758 u107 107),Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z7022 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z7823 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5184 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1846,Z6099,Z1846,Z1846⟩,⟨(R u117 Z2749 117),(R Z7217 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R (R (R Z5192 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6215 u104 104),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u117 Z2764 117),(R Z7228 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z291,Z4350,Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z5479 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R (R Z6788 u68 68) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z7420,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z484,(R (R Z4707 u63 63) u127 127),Z484,Z484⟩,⟨Z1447,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u107 107),Z6889,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3376,(R (R Z7650 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z687,(R (R Z5046 u63 63) u127 127),Z687,Z687⟩,⟨Z1740,(R Z5769 u112 112),Z1740,Z1740⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7030 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3644,(R Z7828 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z5247,Z989,Z989⟩,⟨Z1925,(R Z6679 u104 104),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7262,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4459 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5515 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2163,(R (R Z6829 u28 28) u68 68),Z2163,Z2163⟩,⟨(R u121 Z3059 121),(R Z7452 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4930 u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u62 Z1509 62),(R Z5678 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2344 u125 125),Z6911,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,(R Z7733 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R (R Z5800 u107 107) u112 112),Z1760,Z1760⟩,⟨Z2613,(R Z7072 u28 28),Z2613,Z2613⟩,Z3694⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4164 u84 84) u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1079,(R (R Z5276 u63 63) u127 127),Z1079,Z1079⟩,⟨(R Z1971 u104 104),(R Z6739 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2863 117),Z7303,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4528 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5587 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R Z6848 u68 68),Z2204,Z2204⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7488 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,(R Z4979 u96 96),Z625,Z625⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5707 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2382 126),Z6945,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,(R Z7753 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5131 u84 84) u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1814,(R Z5841 u112 112),Z1814,Z1814⟩,⟨(R Z2662 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4227 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5433 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R (R Z6759 u68 68) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u116 116),Z7350,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4624 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z5612 u96 96),Z1376,Z1376⟩,⟨(R u12 Z2251 12),(R Z6868 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3322,(R (R Z7595 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z652,Z5004,Z652,Z652⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6991,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3593,(R Z7788 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1830,Z6029,Z1830,Z1830⟩,⟨Z2679,Z7182,Z2679,Z2679⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z5225,Z943,Z943⟩,⟨(R Z1894 u53 53),Z6335,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7245,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z295,(R (R Z4367 u63 63) u127 127),Z295,Z295⟩,⟨Z1187,(R Z5488 u112 112),Z1187,Z1187⟩,⟨(R u121 Z2115 121),(R Z6806 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R Z7434 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R (R Z4728 u63 63) u127 127),Z493,Z493⟩,⟨Z1469,Z5653,Z1469,Z1469⟩,⟨Z2310,Z6893,Z2310,Z2310⟩,⟨Z3384,(R Z7693 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z699 u94 94),(R Z5061 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7036 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3651,(R Z7834 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4119 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1931,(R Z6720 u68 68),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z7268,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4474,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5532,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2173,(R (R Z6834 u68 68) u104 104),Z2173,Z2173⟩,⟨(R (R Z3093 u28 28) u64 64),Z7458,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4936 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1520 62),(R Z5688 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,Z6919,Z2348,Z2348⟩,⟨Z3452,(R Z7737 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5106 u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R Z5809 u107 107),Z1764,Z1764⟩,⟨Z2632,(R Z7080 u116 116),Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4180 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u18 18),(R Z5295 u112 112),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1975,(R Z6744 u68 68),Z1975,Z1975⟩,⟨Z2884,Z7325,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),(R Z4562 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5593 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2210,(R Z6852 u68 68),Z2210,Z2210⟩,⟨(R u62 Z3183 62),Z7575,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z631,(R Z4983 u96 96),Z631,Z631⟩,⟨(R (R Z1628 u28 28) u64 64),Z5712,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6964,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R (R Z7764 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z778,(R Z5136 u84 84),Z778,Z778⟩,⟨Z1818,(R (R (R Z5851 u63 63) u112 112) u127 127),Z1818,Z1818⟩,⟨Z2667,(R Z7143 u116 116),Z2667,Z2667⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4249 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z6766 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7360 u28 28) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4648 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R (R Z5618 u96 96) u107 107) u112 112),Z1384,Z1384⟩,⟨(R u12 Z2255 12),(R (R Z6872 u68 68) u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3335,Z7601,Z3335,Z3335⟩⟩,⟨⟨Z661,(R Z5012 u107 107),Z661,Z661⟩,⟨(R u65 Z1703 65),Z5744,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R (R Z6999 u28 28) u116 116),Z2463,Z2463⟩,⟨Z3610,(R Z7798 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5173 u84 84) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z6043,Z1834,Z1834⟩,⟨Z2683,Z7191,Z2683,Z2683⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5235 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1900 117),Z6497,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2786 62),(R Z7251 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4392,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,(R (R Z5498 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R Z6811 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7441,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z519,(R (R Z4732 u63 63) u127 127),Z519,Z519⟩,⟨Z1487,(R (R Z5662 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2323,Z6897,Z2323,Z2323⟩,⟨Z3390,(R Z7700 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z704 u94 94),(R Z5067 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1752,(R (R Z5782 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2581,Z7044,Z2581,Z2581⟩,⟨Z3665,(R (R Z7844 u104 104) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4136 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z5261 u112 112),Z1051,Z1051⟩,⟨Z1937,(R (R Z6726 u68 68) u104 104),Z1937,Z1937⟩,⟨(R Z2848 u53 53),(R Z7283 u104 104),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z329 71),Z4494,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5550 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2185 u122 122),(R (R Z6839 u28 28) u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3104,(R Z7472 u116 116),Z3104,Z3104⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4964,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1556,Z5695,Z1556,Z1556⟩,⟨(R u62 Z2358 62),(R Z6927 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,(R Z7741 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1788,Z1788⟩,⟨Z2652,(R Z7105 u116 116),Z2652,Z2652⟩,Z3716⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u82 Z1108 82),Z5301,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1984 7),(R Z6749 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2891,(R Z7333 u28 28),Z2891,Z2891⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4595 u107 107) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z5599 u96 96) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2243,(R Z6857 u68 68),Z2243,Z2243⟩,⟨(R (R u62 Z3194 62) u64 64),Z7585,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z638,(R Z4988 u96 96),Z638,Z638⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2403,Z6970,Z2403,Z2403⟩,⟨Z3534,(R (R Z7768 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5141 u84 84) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1822,(R (R Z5856 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2671,(R Z7156 u116 116),Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨Z269,(R Z4318 u96 96),Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5455 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z6775 u68 68),Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z7389 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4676,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5632 u96 96) u112 112),Z1388,Z1388⟩,⟨Z2259,(R Z6878 u68 68),Z2259,Z2259⟩,⟨Z3351,Z7615,Z3351,Z3351⟩⟩,⟨⟨Z676,Z5030,Z676,Z676⟩,⟨Z1723,(R (R Z5752 u63 63) u127 127),Z1723,Z1723⟩,⟨(R Z2478 u64 64),Z7019,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3615,(R Z7813 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5180 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1838,(R Z6083 u104 104),Z1838,Z1838⟩,⟨Z2691,Z7199,Z2691,Z2691⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5241 u96 96),Z969,Z969⟩,⟨(R u117 Z1911 117),(R Z6611 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2792 62),(R (R Z7255 u28 28) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4424 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1205,(R (R Z5508 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2157,(R (R Z6816 u68 68) u116 116),Z2157,Z2157⟩,⟨(R u57 Z3022 57),(R Z7446 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4918 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5667,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2334,Z6902,Z2334,Z2334⟩,⟨Z3437,(R Z7723 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),(R Z5090 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1756,Z1756⟩,⟨(R Z2586 u18 18),Z7059,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3677,(R Z7849 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4151 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u117 Z1064 117),(R (R Z5267 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,(R Z6733 u68 68),Z1950,Z1950⟩,⟨(R u117 Z2852 117),(R Z7290 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4511 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R (R Z6844 u28 28) u68 68),Z2194,Z2194⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7482 u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z599,Z4969,Z599,Z599⟩,⟨Z1591,Z5700,Z1591,Z1591⟩,⟨(R u62 Z2365 62),Z6934,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,(R (R Z7749 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1794,(R (R Z5827 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2658,(R Z7126 u116 116),Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨Z194,Z4206,Z194,Z194⟩,⟨(R Z1126 u94 94),(R (R Z5311 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),(R (R Z6754 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2904 u64 64),Z7340,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z387,(R Z4614 u107 107),Z387,Z387⟩,⟨Z1372,(R Z5606 u96 96),Z1372,Z1372⟩,⟨Z2247,(R (R Z6864 u68 68) u104 104),Z2247,Z2247⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7591 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z647,(R Z4993 u107 107),Z647,Z647⟩,⟨(R u1 Z1672 1),(R Z5732 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6979,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3572,Z7779,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5150 u84 84) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1826,Z5866,Z1826,Z1826⟩,⟨Z2675,Z7167,Z2675,Z2675⟩,Z3780⟩⟩,⟨⟨⟨Z287,Z4340,Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5463 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z6782 u68 68),Z2052,Z2052⟩,⟨(R u57 Z2946 57),Z7396,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4691 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1392,(R (R (R (R Z5637 u63 63) u96 96) u112 112) u127 127),Z1392,Z1392⟩,⟨Z2282,Z6884,Z2282,Z2282⟩,⟨Z3359,Z7627,Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z5037 u112 112),Z680,Z680⟩,⟨Z1734,(R Z5759 u107 107),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z7023,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7824 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5185 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6111,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u117 Z2755 117),Z7218,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31580 ok31580)
