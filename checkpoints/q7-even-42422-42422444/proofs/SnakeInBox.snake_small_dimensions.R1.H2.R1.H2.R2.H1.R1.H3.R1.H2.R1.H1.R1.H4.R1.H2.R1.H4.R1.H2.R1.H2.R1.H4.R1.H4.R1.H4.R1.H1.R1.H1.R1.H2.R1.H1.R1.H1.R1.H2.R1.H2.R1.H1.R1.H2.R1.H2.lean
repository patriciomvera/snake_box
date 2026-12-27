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
private def s29253 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 8855355984270085161004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 891800691847462920) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 891800694129475616) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 954873081225707592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 972885284000301124) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704491029) (lf 7379472334386467536924) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 125358016593996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 7453205263087864905748) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 88521223397517) (lf 954865381221548072) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 909815093914058784) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 855766399552307222) (lf 15906676933) (lf 15906676933)) (lf 3260743))) (node (node (node (lf 1138823) (lf 9060401192) (lf 1138823) (lf 1138823)) (node (lf 1333122667058085896) (lf 131952938975276) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12175256455500821782538) (lf 999892582073188360) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1648379043718479918) (lf 891813892429758502) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 647199) (lf 1026937272601968724) (lf 647199) (lf 647199)) (node (lf 91882494649641645491159056) (lf 14630469696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (node (lf 140754200477880) (lf 882809985938522174) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 100065692762246) (lf 102265050841116) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816351084699) (lf 119860995244116) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810651) (lf 7231979442191768993812) (lf 1810651) (lf 1810651)) (lf 3178785)) (node (node (lf 2080595991) (lf 13422362664) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 675616911396012040) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 7010483408616565243930) (lf 131407143297191) (lf 131407143297191)) (lf 3260753))) (node (node (node (lf 4630618117) (lf 954857688062918700) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 130854232637448) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992432) (lf 999890383050244134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8486457146985404858440) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7453250294686092181516) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 972885277557784644) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 109961632350236) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 15435874390) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 6125012669280108625942) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 1318945) (lf 704552) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 101165002031112) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 7305766421785276301338) (lf 66527500754985) (lf 66527500754985)) (lf 3391845))) (node (node (node (lf 2751602697) (lf 1080963973643681803) (lf 2751602697) (lf 2751602697)) (node (lf 1433647) (lf 102260353269818) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 108858631045128) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811059) (lf 101166881767472) (lf 811059) (lf 811059))) (node (node (lf 96767761850508) (lf 1117024658043895920) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015777091763) (lf 131954818023496) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882133) (lf 6493929535256949604372) (lf 66526426882133) (lf 66526426882133)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 131956831289446) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 747680008495218710) (lf 15504023779) (lf 15504023779)) (lf 3211583)) (node (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 82468740972552) (lf 1646665) (lf 1646665)) (node (lf 15906660523) (lf 7010555469509138186272) (lf 15906660523) (lf 15906660523)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 900805696441352220) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 8412670155297269645356) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 87967909806088) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941709) (lf 87967910199328) (lf 1941709) (lf 1941709))) (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 109956934729792) (lf 16040583343) (lf 16040583343)) (node (lf 44535523156041) (lf 7010429357724455305228) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130743) (lf 108864000032838) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 9150359765465805717532) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 9150666036628746534988) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 828753600833699860) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293463)) (node (node (lf 121506840682645) (lf 109955995140136) (lf 121506840682645) (lf 121506840682645)) (node (lf 55530505183301) (lf 101166881873968) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 882787997316579350) (lf 61029942616103) (lf 61029942616103)) (lf 3490121))) (node (node (node (lf 1204363) (lf 131950724382760) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 102266795671606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 891809487940616200) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194319) (lf 999900283486847014) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187975) (lf 14227767307) (lf 1187975) (lf 1187975)) (node (lf 131953275027628) (lf 1117024657037197376) (lf 131953275027628) (lf 131953275027628)) (node (lf 981901281160872082) (lf 7453178237092054122508) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 7969885257028256448574) (lf 1007707) (lf 1007707))) (node (node (lf 1543675913) (lf 85767678853148) (lf 1543675913) (lf 1543675913)) (node (lf 102816283967642) (lf 125358553464916) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810645) (lf 7453367392674450538516) (lf 1810645) (lf 1810645)) (lf 3227943)) (node (node (lf 6375596055) (lf 1035940071326973992) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 792710503452475400) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 828753601236353050) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424597))) (node (node (node (lf 1220741) (lf 1080958476085461003) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057410602) (lf 12214517814) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 100344827939109294114947140) (lf 104458973855752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011731837104) (lf 101166479114282) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731789) (lf 1080989264223535204) (lf 2214731789) (lf 2214731789)) (node (lf 1515699) (lf 1080973869248593992) (lf 1515699) (lf 1515699)) (node (lf 990910679573217428) (lf 792710507210866700) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105585) (lf 108858631127110) (lf 2105585) (lf 2105585))) (node (node (lf 85232590957989897410068490) (lf 9150503880653881835548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 8855464095949909688410) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967054497) (lf 6125039690877872898070) (lf 14967054497) (lf 14967054497)) (lf 3522861)) (node (node (lf 10805829789) (lf 1117018059967332392) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 81369229328392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 855768598575562778) (lf 62129454227497) (lf 62129454227497)) (lf 3539301))) (node (node (node (lf 106507) (lf 918836587893719098) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 7527172404258653405242) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 999910174259494920) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 7453376415266868084784) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 16643981319) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 8855392030659290234956) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 7969669061156398088212) (lf 5973385289) (lf 5973385289)) (lf 3326217)) (node (node (lf 18143888236557) (lf 131951865233436) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 8255242248) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 7969786155846221561878) (lf 1892579) (lf 1892579)) (lf 3350935)) (node (node (lf 1417379) (lf 954857684640202796) (lf 1417379) (lf 1417379)) (node (lf 40136939708425) (lf 1071939182068416520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040681643) (lf 891813892027105312) (lf 16040681643) (lf 16040681643)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 11543429164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 891803990382395400) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177901) (lf 8191120071929467584550) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552966797) (lf 13422878792) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446959) (lf 954875276826345536) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 666609716033650700) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466164312) (lf 118759604551760) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295408773) (lf 100066027552796) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115739) (lf 1026937269984608340) (lf 34638576115739) (lf 34638576115739)) (node (lf 999919527894007962) (lf 7453250299084138692628) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195163)) (node (node (lf 990879889489084556) (lf 524328) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115941660810297348) (lf 909823890007081008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65428391780391) (lf 891795196571336726) (lf 65428391780391) (lf 65428391780391)) (lf 3342667))) (node (node (node (lf 1597587) (lf 327691) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 1116992771199598646) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 104465953177608) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 7453340380972290916390) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302667) (lf 136348502523990) (lf 1302667) (lf 1302667)) (node (lf 131953275011216) (lf 918844280918343752) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726248130400632900) (lf 7453205258689818394636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007677) (lf 8191264200311683235902) (lf 1007677) (lf 1007677))) (node (node (lf 5972877321) (lf 7527172387765978988572) (lf 5972877321) (lf 5972877321)) (node (lf 4094124061) (lf 9150666041026793046100) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 7969885233938512265236) (lf 14832803997) (lf 14832803997)) (lf 3375401)) (node (node (lf 12819112095) (lf 116554004594728) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 891789696731021320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 8191102050933888303130) (lf 62129454243941) (lf 62129454243941)) (lf 3490135))) (node (node (node (lf 73735) (lf 900819990092513334) (lf 73735) (lf 73735)) (node (lf 11879686315) (lf 125356540198966) (lf 11879686315) (lf 11879686315)) (node (lf 130305886871749) (lf 909834881834975240) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663525040) (lf 909820588586516522) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 3288473609) (lf 15301640203) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 8486529204579442917448) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 7453340366678639755276) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 1071975465952673872) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 8486457122796149047324) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192414) (lf 136354072559706) (lf 105015844192414) (lf 105015844192414)) (node (lf 140752388325592) (lf 7453205264187376533526) (lf 140752388325592) (lf 140752388325592)) (lf 3359031)) (node (node (lf 2886000675) (lf 15435874344) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 720658405899026440) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642313) (lf 8781559990880253329434) (lf 66528037642313) (lf 66528037642313)) (lf 3309935))) (node (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 112162668904506) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 122052099571720) (lf 5302214727) (lf 5302214727)) (node (lf 135255098540210) (lf 8781623053369664536624) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 774704900767809564) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1117004865827684428) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 7010456383720266088468) (lf 16711885013) (lf 16711885013)) (lf 3260685)) (node (node (lf 51129237069837) (lf 94563771711528) (lf 51129237069837) (lf 51129237069837)) (node (lf 13356277955) (lf 792710508485935116) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 909828289865531414) (lf 1859747) (lf 1859747)) (lf 3473729)) (node (node (lf 1876141) (lf 11543248940) (lf 1876141) (lf 1876141)) (node (lf 57730333745223) (lf 882790193923571720) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857723052202) (lf 101165808025632) (lf 130857723052202) (lf 130857723052202)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 9328656424) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 9150611975841031946284) (lf 57727649128487) (lf 57727649128487)) (node (lf 14497161412) (lf 91266444738568) (lf 14497161412) (lf 14497161412)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 13691314252) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446953) (lf 116554004594752) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (node (lf 141303956299961) (lf 122058139566174) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5838921751) (lf 7822257242551085383708) (lf 5838921751) (lf 5838921751)) (node (lf 94905178115550791936065562) (lf 14227783764) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869853) (lf 792714905257377812) (lf 6241869853) (lf 6241869853)) (lf 3326235)) (node (node (lf 2214846491) (lf 1026930672914726952) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 107760394567748) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 909809595080851478) (lf 131407143526567) (lf 131407143526567)) (lf 3490125))) (node (node (node (lf 872488965) (lf 837764098019508268) (lf 872488965) (lf 872488965)) (node (lf 11745452195) (lf 8855337975369133785142) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 12348686344) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 7453376409769309945894) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433735) (lf 1026940571136852058) (lf 1433735) (lf 1433735)) (node (lf 1532083) (lf 8855355999663247949896) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400518164) (lf 7453232280287582666764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 761917) (lf 972881980096708670) (lf 761917) (lf 761917))) (node (node (lf 5972959241) (lf 8412616103305648078876) (lf 5972959241) (lf 5972959241)) (node (lf 1564735) (lf 1117012562409111638) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 8191264177221939052564) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162411)) (node (node (lf 14966579355) (lf 14227767336) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 76972793364488) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642343) (lf 7453277323980437848090) (lf 66528037642343) (lf 66528037642343)) (lf 3318163))) (node (node (node (lf 1237127) (lf 981884783653765174) (lf 1237127) (lf 1237127)) (node (lf 15906250925) (lf 136351656640566) (lf 15906250925) (lf 15906250925)) (node (lf 130305886822541) (lf 909835981346619400) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 972870984980430890) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1117019160754192486) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 8855473093253559795784) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 8191264172823892541452) (lf 52232641372183) (lf 52232641372183)) (lf 3482023)) (node (node (lf 120409073868947) (lf 1116978477548617756) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356260913) (lf 9150666049822886068324) (lf 35738356260913) (lf 35738356260913)) (node (lf 140752254075040) (lf 828753600967917590) (lf 140752254075040) (lf 140752254075040)) (lf 3359035)) (node (node (lf 1400995) (lf 100067101294636) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 101165136265224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960227) (lf 7453232291282698944544) (lf 16040960227) (lf 16040960227)) (lf 3457393))) (node (node (node (lf 1155085) (lf 1105984) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 119859250413626) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 130849266532360) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 972881985465417790) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1116978477548240924) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 9150566957436944203852) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 6493974571253223391252) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 85837127663781805736280076) (lf 900819985864507432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 792714906532446228) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219359170628) (lf 1071957876451164182) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3178821)) (node (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 747685501624123400) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194661) (lf 7969849211738563002400) (lf 7584194661) (lf 7584194661)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 9150503889449974857772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333810761) (lf 909815090625380360) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 909815091028377632) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787525) (lf 954873077803057163) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 6272559594774731063308) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 107764488405060) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 7527046286976412385308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 8855473095452583051340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 7969714097152671875092) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 86322065875085) (lf 1026922976333217832) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 101166210834470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129757741859012) (lf 7453367393773962166294) (lf 129757741859012) (lf 129757741859012)) (lf 3293511))) (node (node (node (lf 1204359) (lf 125353654517800) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929608) (lf 136350985551916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12175256455500754599946) (lf 93465468026888) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503521126143398363182) (lf 909828290939273254) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 1035944471588290644) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 1080989262411497536) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315055288) (lf 7969876249829001691198) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100066162565254) (lf 900805692213428252) (lf 100066162565254) (lf 100066162565254)) (node (lf 104466155454634) (lf 8486529211176512684116) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853205) (lf 7453340371076686266388) (lf 14832853205) (lf 14832853205)) (lf 3277089)) (node (node (lf 4228112411) (lf 954875276826345512) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 693631310173929480) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805189808295) (lf 7305631313796454940698) (lf 135805189808295) (lf 135805189808295)) (lf 3293521))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 882809985133166600) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 972868785957175334) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600842271574581133446) (lf 14630871130) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 8855392028460266979400) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 7969759128750899150860) (lf 121510599237829) (lf 121510599237829)) (node (lf 17181802716) (lf 107759119499332) (lf 17181802716) (lf 17181802716))) (node (node (lf 85231410240267290920763402) (lf 8412634117704157593628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 1117024657037197398) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610177917086) (lf 7010456384819777716246) (lf 122610177917086) (lf 122610177917086)) (lf 3391789)) (node (node (lf 4362346525) (lf 14630469672) (lf 4362346525) (lf 4362346525)) (node (lf 56630687899719) (lf 855765297221763080) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 7453340374375221149722) (lf 57731273269289) (lf 57731273269289)) (lf 3424613))) (node (node (node (lf 4899282953) (lf 12214919222) (lf 4899282953) (lf 4899282953)) (node (lf 3288719403) (lf 1026922976333267002) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 1071965570347876360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 7453340386469849055280) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 136352864600136) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 828744804740546580) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 125354795368476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187618913386528) (lf 136354877866086) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1876195) (lf 7453250300183650320406) (lf 1876195) (lf 1876195)) (lf 3244351)) (node (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 972859988789870600) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906463915) (lf 7453277327278972731424) (lf 15906463915) (lf 15906463915)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 954848892238331932) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 8855392013067104190508) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877828) (lf 765703198936973320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941677) (lf 828755801064947750) (lf 1941677) (lf 1941677))) (node (node (lf 95118293049477) (lf 1035937874786959432) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 1035937872303685696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 7231790286609372577804) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 1071965575314260038) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 94568469331996) (lf 10537312389) (lf 10537312389)) (node (lf 16644513974) (lf 131955086458956) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867162) (lf 7453232284685629177876) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326231)) (node (node (lf 121506840682637) (lf 112155286831144) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 101166881923120) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427989127207) (lf 7453376400973216923670) (lf 65427989127207) (lf 65427989127207)) (lf 3162443))) (node (node (node (lf 1335435) (lf 136348770959400) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 900819985864589366) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980291) (lf 909823886718533640) (lf 13758980291) (lf 13758980291)) (node (lf 16175194287) (lf 101166210678822) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302673) (lf 119856096297046) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 16107044928) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 6125039685380314759180) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 891817186803892286) (lf 1007675) (lf 1007675))) (node (node (lf 5972877333) (lf 1026906483658850332) (lf 5972877333) (lf 5972877333)) (node (lf 855786745484361882) (lf 8855473099850629562452) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810637) (lf 882786896194338836) (lf 1810637) (lf 1810637)) (lf 3260711)) (node (node (lf 6375858207) (lf 1080976068271767592) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 101164465094664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 7010510430214329516058) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 11543085063) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 119858981978166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 972881979022753800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507124990128) (lf 7453340383171314171946) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 1466517) (lf 13422477384) (lf 1466517) (lf 1466517)) (node (lf 972894631594852500) (lf 909828289194442764) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 972886378143219782) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 112160655638556) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 125358956118106) (lf 105015911309471) (lf 105015911309471)) (node (lf 17248805025) (lf 6493974572352735019030) (lf 17248805025) (lf 17248805025)) (lf 3178801)) (node (node (lf 10805813393) (lf 15301640232) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848774) (lf 972858889278226440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 909811792493494298) (lf 66527500738633) (lf 66527500738633)) (lf 3457383))) (node (node (node (lf 221195) (lf 981886982677020730) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8855337977568157040698) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 111057654333448) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 972874282441506864) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 9150539935839179931724) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 675621314945531924) (lf 8120901717) (lf 8120901717)) (lf 3178765)) (node (node (lf 51129505521691) (lf 136349911810076) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033746499) (lf 666609718516678668) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 792716004769005590) (lf 15504007363) (lf 15504007363)) (lf 3375425)) (node (node (lf 15369347235) (lf 1026915279751872556) (lf 15369347235) (lf 15369347235)) (node (lf 48933703852103) (lf 747682203089190920) (lf 48933703852103) (lf 48933703852103)) (node (lf 15235375275) (lf 909828290536620064) (lf 15235375275) (lf 15235375275)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 100064886702120) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 9150566939844758159404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118760746303684) (lf 909818389160312840) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676941) (lf 828759099599880230) (lf 15906676941) (lf 15906676941))) (node (node (lf 6346382602072256233604) (lf 13422911560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 1026932871938015296) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716465226540220432) (lf 7969660049559096819724) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1693419988264583272) (lf 12348883024) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 837755296893321244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1035944469373567060) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 7010555462912068419604) (lf 1810525) (lf 1810525)) (lf 3244315)) (node (node (lf 990878240020267148) (lf 918844280247222312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342723) (lf 96765278486576) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 909809593470238742) (lf 61029808136231) (lf 61029808136231)) (lf 3391821))) (node (node (node (lf 1597603) (lf 1138728) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 12214337590) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 107764488110088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 7969849215037097885734) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433739) (lf 1106006) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 8043699260418551283784) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 720652911562194956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958573) (lf 8781560010671462629438) (lf 958573) (lf 958573))) (node (node (lf 2214764553) (lf 7822320292945868685340) (lf 2214764553) (lf 2214764553)) (node (lf 4362575917) (lf 131955623329876) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 891794097059708948) (lf 14832738461) (lf 14832738461)) (lf 3408169)) (node (node (lf 14966595743) (lf 1026937269984591912) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 909804095508938760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 828755800259641370) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 188423) (lf 918834388602028086) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 8855473083357955145782) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 107757508788232) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 7969903260431649685546) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 15301959780) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 8855464086054305038408) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 7969849200743446724620) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 1071975465952804952) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 8855392004271011168284) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844126878) (lf 8855473108646722584676) (lf 105015844126878) (lf 105015844126878)) (node (lf 122060556402848) (lf 7969714098252183502870) (lf 122060556402848) (lf 122060556402848)) (lf 3408183)) (node (node (lf 3422871587) (lf 1117024657037197352) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 747680004065902600) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 972862188887408666) (lf 66528037642281) (lf 66528037642281)) (lf 3342703))) (node (node (node (lf 1269899) (lf 109955995140107) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 8855392020763685584954) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 6979977224) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 999895881279586352) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 900805692213231644) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 13690912844) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026697) (lf 7305604288900155785236) (lf 136903762026697) (lf 136903762026697)) (lf 3293453)) (node (node (lf 18143888187405) (lf 1026915279751708712) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 882782501033508876) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 972878684648833046) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 15369347205) (lf 7527172396562072010796) (lf 15369347205) (lf 15369347205)) (node (lf 48933166964745) (lf 891797393312530440) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757540335786) (lf 1071957877122252832) (lf 129757540335786) (lf 129757540335786)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 109960491499560) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 125355869110316) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 882798990016725000) (lf 1663051) (lf 1663051)) (node (lf 62129856897103) (lf 792724800862027814) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7527046286980775231620) (lf 13690830859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 1080980466318344256) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 7231799293808627335180) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 130854232637544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517546408279781031942) (lf 837755298369716252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 8412697198885266473044) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 855785094202769428) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 2214846487) (lf 1035937872303685672) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 111058526797898) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 82470352060438) (lf 127008828350631) (lf 127008828350631)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 900814492534374444) (lf 1409359877) (lf 1409359877)) (node (lf 12550791339) (lf 109963377180726) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710789) (lf 118759604551688) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856716849) (lf 909818389563260966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 1035947770123173978) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 9150503904843137646664) (lf 1466531) (lf 1466531)) (node (lf 121510599237843) (lf 747674510937079820) (lf 121510599237843) (lf 121510599237843)) (node (lf 14020074998952721350716) (lf 891820483728162884) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1261056275651919880) (lf 8486403079600620503068) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356244535) (lf 14630469718) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576312102422429726) (lf 8781559987581718446100) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3195179)) (node (node (lf 12819095703) (lf 119852807929896) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 720657306387382280) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 909828290133966874) (lf 62129454243913) (lf 62129454243913)) (lf 3342687))) (node (node (node (lf 1368199) (lf 1026920779927552054) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 900822184887844922) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464516) (lf 108857020432392) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007715) (lf 855785096081817648) (lf 1007715) (lf 1007715))) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 9150620998433449492552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 972854492306014220) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 10469687324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 131956697071716) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 7010510428015306260502) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 1466531) (lf 837764092986343468) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 855766396733407240) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960203) (lf 747685506053357600) (lf 16040960203) (lf 16040960203)) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 524299) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 8855464078357723643962) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 5534689831825006821388) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 104465953521726) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 10469310492) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 119860458373196) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 828750302298767380) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 85837127663780156267462668) (lf 1026920777309929512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 909811794976522266) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426180) (lf 7453340372176197894166) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162439)) (node (node (lf 56628540153895) (lf 7822338316140471222316) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 792721498568917000) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194637) (lf 855771897110446112) (lf 7584194637) (lf 7584194637)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 112161729380396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 87966299193352) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974509) (lf 8191264183819008819232) (lf 1974509) (lf 1974509))) (node (node (lf 95118293082253) (lf 109960223178824) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 918844280247222336) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 6493920523659648335884) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 108863999836230) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 9150621000632472748108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 720657311219318804) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 121506572230805) (lf 1080966172666970152) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 909820591069544490) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 882787995705966614) (lf 1892455) (lf 1892455)) (lf 3342663))) (node (node (node (lf 1335431) (lf 126453166161960) (lf 1335431) (lf 1335431)) (node (lf 1333122667527872520) (lf 837769590544482358) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 120410416455883) (lf 101166881308680) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648378493358686254) (lf 101166210482214) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81605370723245044590002182) (lf 1035944471856726100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 15301640256) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (node (lf 136905708208312) (lf 882809987549134910) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 819742003734659206) (lf 918820090991345692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454618) (lf 8855464092651374805076) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853197) (lf 7969849205141493235732) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 6375596059) (lf 981896874993221672) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 747674506507681800) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 7453205266386399789082) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342673))) (node (node (node (lf 1155205) (lf 94567060389932) (lf 1155205) (lf 1155205)) (node (lf 59926672416781) (lf 1026920777310191670) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 891817184522125320) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192107185) (lf 7453277332776530870314) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187857) (lf 1035953267949748324) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9150539933640156676168) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 7453277316283856453644) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018097) (lf 972885278631592004) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893667069982) (lf 16107044950) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967087321) (lf 7453178242589612261398) (lf 14967087321) (lf 14967087321)) (lf 3440941)) (node (node (lf 4362346513) (lf 1035953265466703912) (lf 4362346513) (lf 4362346513)) (node (lf 56630151012419) (lf 891794094777597960) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642341) (lf 7969849208440028119066) (lf 66528037642341) (lf 66528037642341)) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 12214255627) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1116994970222854202) (lf 3288719399) (lf 3288719399)) (node (lf 1062970472097415308) (lf 111056043720712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 7969849220534656024624) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 16107044875) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 8412670172889455689804) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 7010438369321756573716) (lf 5973401673) (lf 5973401673)) (lf 3227913)) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 828759098526138390) (lf 15369789635) (lf 15369789635)) (lf 3277119)) (node (node (lf 12013887651) (lf 900814488306450476) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 999881586956746760) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040878283) (lf 792721502327144480) (lf 16040878283) (lf 16040878283)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 1026906486276390940) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 116559775957036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527523827993837576) (lf 101166210138120) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175177957) (lf 7010528451209908797478) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479093893) (lf 1080973870792310856) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1117002666804314176) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 7305577262904345001996) (lf 62127843418185) (lf 62127843418185)) (node (lf 136356019617974) (lf 111063023091786) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117108525670533) (lf 6863008536317934354460) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 7969741118750436147220) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522841)) (node (node (lf 720662262378037388) (lf 125351036977192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 855780694075883568) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 891795194960723990) (lf 57731273252903) (lf 57731273252903)) (lf 3195211))) (node (node (node (lf 1597579) (lf 327687) (lf 1597579) (lf 1597579)) (node (lf 10994520702001000833034) (lf 918834384642506806) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698520779) (lf 972874282441244680) (lf 14698520779) (lf 14698520779)) (node (lf 132507192058063) (lf 1071957877524906022) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433745) (lf 126453166162006) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 16643981376) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51133264076869) (lf 7010483400919983849484) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007725) (lf 909831583702794302) (lf 1007725) (lf 1007725))) (node (node (lf 2214780937) (lf 1116978477548437532) (lf 2214780937) (lf 2214780937)) (node (lf 4362575931) (lf 9150621005030519259220) (lf 4362575931) (lf 4362575931)) (node (lf 1810589) (lf 882786897804951572) (lf 1810589) (lf 1810589)) (lf 3309863)) (node (node (lf 10805829787) (lf 1117004865827602472) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 855760899175186440) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 7305658335394219212826) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490133))) (node (node (node (lf 1613957) (lf 11543085067) (lf 1613957) (lf 1613957)) (node (lf 11068532865973856059404) (lf 8486529194683838267446) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114897932) (lf 104460584468488) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011731837104) (lf 7453367404769078444074) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957261) (lf 1117018061242564708) (lf 5435957261) (lf 5435957261)) (node (lf 1515669) (lf 8855419050058031251528) (lf 1515669) (lf 1515669)) (node (lf 990909030104334484) (lf 972878683977744396) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 972888576092667978) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 954848888681562140) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 126458467762266) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832836769) (lf 828750302432985110) (lf 14832836769) (lf 14832836769)) (lf 3211569)) (node (node (lf 88521290514576) (lf 1080990361923141672) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 999880487445102600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738601) (lf 7969903251635556663322) (lf 66527500738601) (lf 66527500738601)) (lf 3244399))) (node (node (node (lf 352267) (lf 12483354682) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 109963645616186) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 1071967769371164680) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 96764003221552) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 116561923440716) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 6125012668180596998164) (lf 8120901705) (lf 8120901705)) (lf 3195149)) (node (node (lf 15944730714125) (lf 900814488306286632) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 666609718919331852) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 855785094336987158) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 1876131) (lf 1080958476085624876) (lf 1876131) (lf 1876131)) (node (lf 57729796874311) (lf 765696601867108360) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857723248842) (lf 972878685319921696) (lf 130857723248842) (lf 130857723248842)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258474024971) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 119858310889516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490503876) (lf 91264834125832) (lf 13490503876) (lf 13490503876)) (node (lf 15906676909) (lf 7010555472807673069606) (lf 15906676909) (lf 15906676909))) (node (node (lf 7526974222789667537028) (lf 112159246434380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 1117004865827602496) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540187664) (lf 8191020978444014092300) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1693419988264583256) (lf 118759604682840) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3691241495) (lf 7379535384781250838556) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550665770) (lf 1080980466318360660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869909) (lf 7453277320681902964756) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 990879889489035404) (lf 954873077803057192) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111478853827) (lf 104465953628222) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 7969903249436533407766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 819749699241558060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 7527172402059630149686) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 108863999754248) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8191210143922015158310) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 704523) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 8412634141893413404744) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 6494001588452941152268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 893021) (lf 972881979022901310) (lf 893021) (lf 893021))) (node (node (lf 5972959253) (lf 900805693153017884) (lf 5972959253) (lf 5972959253)) (node (lf 4362575901) (lf 136353669906516) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 909808493958610964) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 10671579287) (lf 1035944469373550632) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 76971182751752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 7453250302382673575962) (lf 57731273498697) (lf 57731273498697)) (lf 3391835))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 11611234445) (lf 126456051843126) (lf 11611234445) (lf 11611234445)) (node (lf 130305886871693) (lf 972885277557686280) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 8191264189316566958122) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 1080990363466727526) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 9150611991234194735176) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 909804095912099852) (lf 52232641470535) (lf 52232641470535)) (lf 3350935)) (node (node (lf 120407194820755) (lf 116558702215196) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015575691422) (lf 9150621013826612281444) (lf 105015575691422) (lf 105015575691422)) (node (lf 140752388325536) (lf 720658410730946582) (lf 140752388325536) (lf 140752388325536)) (lf 3424567)) (node (node (lf 6644097059) (lf 16107044904) (lf 6644097059) (lf 6644097059)) (node (lf 127007486173379) (lf 765694402843820040) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129453998121) (lf 6494001599448057430048) (lf 62129453998121) (lf 62129453998121)) (lf 3408241))) (node (node (node (lf 1400971) (lf 109960491499584) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 118754235842568) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 909831590682116158) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 918820090991149084) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8412697194487219961932) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 7453178241490100633620) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 51129505521677) (lf 1116987273641295912) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161584323) (lf 891789700288266252) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 999900282413105174) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522881)) (node (node (lf 1876101) (lf 8412616112101741101100) (lf 1876101) (lf 1876101)) (node (lf 57729259986953) (lf 909811792090447880) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857051963562) (lf 7231979448788838760480) (lf 130857051963562) (lf 130857051963562)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 112155286634503) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 126455380754476) (lf 57727649128457) (lf 57727649128457)) (node (lf 99739700883462732043010058) (lf 891806189405683720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648379043718676526) (lf 855785095410728998) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 253969) (lf 116557292945492) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 14227767360) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 7453160222693544607756) (lf 6107619411) (lf 6107619411)) (node (lf 141303956054201) (lf 7305793463174249873470) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 819742003734659206) (lf 8412553052910864777244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 8855419056655101018196) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 909828289731313684) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 4228128799) (lf 1080973869248479272) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 111058929451082) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 972859989864153110) (lf 135805726941383) (lf 135805726941383)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 900814488306286603) (lf 4630585349) (lf 4630585349)) (node (lf 12550758563) (lf 112162400469046) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 122058139484168) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 7969903258232626429990) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 112163608428616) (lf 1466515) (lf 1466515)) (node (lf 119311307530437) (lf 6494019602851450667020) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105581) (lf 7969885260326791331908) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 8855337961075482624028) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 15301640278) (lf 35738356244527) (lf 35738356244527)) (node (lf 1576312102153994270) (lf 81370840432660) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3244331)) (node (node (lf 14966579351) (lf 125351037157416) (lf 14966579351) (lf 14966579351)) (node (lf 43435608825923) (lf 747678904554258440) (lf 43435608825923) (lf 43435608825923)) (node (lf 62129454243881) (lf 972878684917268506) (lf 62129454243881) (lf 62129454243881)) (lf 3514795))) (node (node (node (lf 1630343) (lf 1035927979182309430) (lf 1630343) (lf 1630343)) (node (lf 15906218125) (lf 918836583665762362) (lf 15906218125) (lf 15906218125)) (node (lf 990904631520952460) (lf 972886377069330440) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007699) (lf 909828291610361904) (lf 1007699) (lf 1007699))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 126457259802696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 5903633724897170210836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 8412697168098940895260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047702576) (lf 136354743648356) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913040483) (lf 7453232285785140805654) (lf 6913040483) (lf 6913040483)) (lf 3440955)) (node (node (lf 1859747) (lf 7527109346167288709164) (lf 1859747) (lf 1859747)) (node (lf 1035941177416278150) (lf 891795194289242120) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040960171) (lf 7453250305681208459296) (lf 16040960171) (lf 16040960171)) (lf 3506545))) (node (node (node (lf 80999653353768227677749252) (lf 918844280247222283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 5682263784414951669772) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 891820490707484740) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 6862963500321660567580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8855464088253328293964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584816600607743361050) (lf 7010483405318030360596) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 85837127663781805736230924) (lf 1035927976698888232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235342531) (lf 909811795379175450) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418583777348) (lf 7969849206241004863510) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3211591)) (node (node (lf 88858040197222780681601030) (lf 918828887755554860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 101165807435784) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194605) (lf 7453376406470775062560) (lf 7584194605) (lf 7584194605)) (lf 3441021))))) (node (node (node (node (node (lf 548869) (lf 85771235426332) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 954857684774584364) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729796874249) (lf 972865486348091400) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941733) (lf 8781559994178788212768) (lf 1941733) (lf 1941733))) (node (node (lf 112710479126669) (lf 109960491614280) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 954873077803057216) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 828743704692031500) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 972886383511928902) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 8412490002516081475612) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 126457528238156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 6494001592850987663380) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 88521223348365) (lf 12482723880) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 909820591472197674) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 7969876227838769135638) (lf 61029942616135) (lf 61029942616135)) (lf 3457353))) (node (node (node (lf 1597575) (lf 131948911853579) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 7822257256844736544822) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 855780690384781320) (lf 13893214411) (lf 13893214411)) (node (lf 16175194343) (lf 972878685722574886) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187979) (lf 14228185172) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 15435874368) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 7305604284502109274124) (lf 14698569875) (lf 14698569875)) (node (lf 140754200232120) (lf 7453376422963449479230) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 2214780949) (lf 954848888547180572) (lf 2214780949) (lf 2214780949)) (node (lf 104466155389082) (lf 9150611997831264501844) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853149) (lf 855765300040679444) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 4228112407) (lf 1026932871938015272) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 765688905285599240) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 6272640667264605274138) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 981879282806915083) (lf 13221601413) (lf 13221601413)) (node (lf 11068316686594672508940) (lf 1116992771199778870) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 59928551661581) (lf 909831583300042760) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663541484) (lf 909828291207708714) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140957193) (lf 1080989263955099748) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573217476) (lf 792710505600253964) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105593) (lf 972886377069412422) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957989897477251082) (lf 8855355975473992138780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732412989545260630046) (lf 16643981398) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17248805081) (lf 8191048005539336503318) (lf 17248805081) (lf 17248805081)) (lf 3457325)) (node (node (lf 10625612834976808796176) (lf 1080989262411497512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 909808493555515400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 8191210137324945391642) (lf 62129454227529) (lf 62129454227529)) (lf 3506533))) (node (node (node (lf 1138699) (lf 900822189384204346) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 12482773050) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 972888576092618760) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 855780693203468336) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 16107266160) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 8486457149184428113996) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 7453160227091591118868) (lf 8120901719) (lf 8120901719)) (lf 3293449)) (node (node (lf 18143888236565) (lf 126454307012636) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 7852589064) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7453277321781414592534) (lf 15369789603) (lf 15369789603)) (lf 3309887)) (node (node (lf 15235113123) (lf 918828887084367916) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 82470351585288) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040878251) (lf 855785095008075808) (lf 16040878251) (lf 16040878251)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 1035913685262712860) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1080958476085805100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485861384) (lf 855775192826560520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175177933) (lf 7453250308979743342630) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835717) (lf 1117002667811340360) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189365801) (lf 13422362688) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396576851988690042896) (lf 7453151215494289850380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 972888582535184458) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 819740898383806492) (lf 14295474325) (lf 14295474325)) (node (lf 34638576115755) (lf 981901273039814740) (lf 34638576115755) (lf 34638576115755)) (node (lf 990912328639266970) (lf 747678908983590932) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162395)) (node (node (lf 990879889489084564) (lf 136347495432232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926090784102505085681668) (lf 891809491497566256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365607) (lf 7969885235038023893014) (lf 61029808365607) (lf 61029808365607)) (lf 3244363))) (node (node (node (lf 1335443) (lf 1105960) (lf 1335443) (lf 1335443)) (node (lf 10994520702000933650442) (lf 1080963973643763766) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 96764002959368) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 7305766428382346068006) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 131950455947350) (lf 1695889) (lf 1695889)) (node (lf 131953275027600) (lf 7822338331533634011208) (lf 131953275027600) (lf 131953275027600)) (node (lf 48933972254741) (lf 7305631306099873546252) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007709) (lf 7969903271426765963326) (lf 1007709) (lf 1007709))) (node (node (lf 5972959255) (lf 10469507100) (lf 5972959255) (lf 5972959255)) (node (lf 4094124077) (lf 126458065109076) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 891794095449096212) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 10805829783) (lf 13690830888) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 882782497342062600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 7453232287984164061210) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539285))) (node (node (node (lf 1105927) (lf 837769595577647158) (lf 1105927) (lf 1105927)) (node (lf 11068532865974057410572) (lf 8855464076158700388406) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793849541) (lf 891820483057057800) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663541424) (lf 7453376411968333201450) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (node (lf 12349489300) (lf 119860189937736) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573102740) (lf 101164465848332) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227907) (lf 118754235842640) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 8412670146501176623132) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 131956025983066) (lf 105015844192430) (lf 105015844192430)) (node (lf 17248755873) (lf 7010483406417541988374) (lf 17248755873) (lf 17248755873)) (lf 3309873)) (node (node (lf 1335331) (lf 1117019159478976552) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 81370839941128) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731139051561) (lf 8191264180520473935898) (lf 57731139051561) (lf 57731139051561)) (lf 3285391))) (node (node (node (lf 614411) (lf 12482723851) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8855355991966666555450) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 118753162035208) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 972874283515314224) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 16644137080) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1026932871938097228) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 6272586620770541846548) (lf 14564368585) (lf 14564368585)) (lf 3244301)) (node (node (lf 33537051025421) (lf 954857684640038952) (lf 33537051025421) (lf 33537051025421)) (node (lf 6644359235) (lf 675616918174089228) (lf 6644359235) (lf 6644359235)) (node (lf 1859779) (lf 891813891356016662) (lf 1859779) (lf 1859779)) (lf 3440961)) (node (node (lf 1417349) (lf 1116987273641459756) (lf 1417349) (lf 1417349)) (node (lf 44535120453641) (lf 101165404733448) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857723248810) (lf 999900283084193824) (lf 130857723248810) (lf 130857723248810)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 102263909990440) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 8855464070661142249516) (lf 26940786663433) (lf 26940786663433)) (node (lf 14497161414) (lf 972868784883023880) (lf 14497161414) (lf 14497161414)) (node (lf 15906480301) (lf 7453277330577507614758) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 13690830855) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 13690830912) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 1071975470918910040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5838725143) (lf 7527109337371195686940) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 1117009263874195540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 7969786154746709934100) (lf 6241869901) (lf 6241869901)) (lf 3293467)) (node (node (lf 1302559) (lf 109956934729768) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 104461859881022) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 8191264178321450680342) (lf 131407143526599) (lf 131407143526599)) (lf 3457357))) (node (node (node (lf 1089541) (lf 837764092583575563) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 900819986804178998) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 111063023042568) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 855775195645329446) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302663) (lf 1138774) (lf 1302663) (lf 1302663)) (node (lf 1499315) (lf 8486421118188385828936) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 828753600296828940) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 892989) (lf 104460584615998) (lf 892989) (lf 892989))) (node (node (lf 5972860937) (lf 8043681221830785957916) (lf 5972860937) (lf 5972860937)) (node (lf 4094009373) (lf 1080983764853276758) (lf 4094009373) (lf 4094009373)) (node (lf 52232909938767) (lf 7969903248337021779988) (lf 52232909938767) (lf 52232909938767)) (lf 3522857)) (node (node (lf 12819095707) (lf 1117009263874179112) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 999876089398525960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 7969759136447480545306) (lf 57731273498665) (lf 57731273498665)) (lf 3277151))) (node (node (node (lf 581639) (lf 100064618528822) (lf 581639) (lf 581639)) (node (lf 11879686285) (lf 131953610063926) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 107759119400968) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 909820590197129258) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 1080990363735162982) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 125357748158536) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 7969903243938975268876) (lf 65427317907527) (lf 65427317907527)) (lf 3449251)) (node (node (lf 120409073901723) (lf 981870486714236956) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 126459138850916) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140752388292768) (lf 6494001593950499291158) (lf 140752388292768) (lf 140752388292768)) (lf 3522871)) (node (node (lf 1368227) (lf 16643981352) (lf 1368227) (lf 1368227)) (node (lf 927851487757353094) (lf 792716001010696200) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500509225) (lf 828753601639006240) (lf 66527500509225) (lf 66527500509225)) (lf 3441009))) (node (node (node (lf 1663115) (lf 119856096297024) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 12482953274) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 122052770775048) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 104465953325118) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 954848888546983964) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 8855419052257054507084) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354006204616) (lf 6125039689778361270292) (lf 136354006204616) (lf 136354006204616)) (lf 3162383)) (node (node (lf 85837127663781805736280084) (lf 11543085096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 972854493581082636) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418583777378) (lf 101165136936982) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3547567)) (node (node (lf 125355869618308) (lf 8855337969871575646252) (lf 125355869618308) (lf 125355869618308)) (node (lf 48933703852101) (lf 999883785980035080) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 7453340377673756033056) (lf 1941613) (lf 1941613)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 116553870016523) (lf 1597573) (lf 1597573)) (node (lf 1333122667527872550) (lf 9150666019036560490540) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 12175202411205714526218) (lf 909820588183601160) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503521126143398363182) (lf 882806693175001126) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647185) (lf 1026937272333533268) (lf 647185) (lf 647185)) (node (lf 91882494582086001678942224) (lf 704576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698586323) (lf 675616915288408076) (lf 14698586323) (lf 14698586323)) (node (lf 140754200477912) (lf 7453367415764194721854) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 86871553228934) (lf 9150422815860589019164) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 9150566961834990714964) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 972878684514615316) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 6375612447) (lf 1117002666804314152) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 666609712007053320) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 6125039693076896153626) (lf 135805726941351) (lf 135805726941351)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 918828887084204043) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 954863182332723254) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140421) (lf 12348882952) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992464) (lf 8191264187117543702566) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 8412670170690432434248) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 7231889365801174908940) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105565) (lf 891820485338775620) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 1117019159478976598) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070927) (lf 972858890352525332) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 14966841503) (lf 136347495612456) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 792714901499052040) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755017) (lf 101165405372442) (lf 66527500755017) (lf 66527500755017)) (lf 3375461))) (node (node (node (lf 4899020805) (lf 1080963975187660854) (lf 4899020805) (lf 4899020805)) (node (lf 1062946280693907596) (lf 954865381221597242) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062962225558880396) (lf 999907975236206600) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 972878686393663536) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 15436177510) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503480342) (lf 9150666034429723279432) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 6124994653782087483412) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 8855419025868775440412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1441187619047702560) (lf 9150666050922397696102) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6778806307) (lf 7969741119849947774998) (lf 6778806307) (lf 6778806307)) (lf 3162431)) (node (node (lf 11476983971) (lf 7822257251347178405932) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 909809593067159560) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906660555) (lf 828759099197227040) (lf 15906660555) (lf 15906660555)) (lf 3359091))) (node (node (node (lf 81000833945388945089052676) (lf 918844284475113544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 5903624713299868942348) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 107764488208452) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 774704902110019612) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9150611993433217990732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 7305631310497920057364) (lf 122610379350171) (lf 122610379350171)) (lf 3293455)) (node (node (lf 88521223397525) (lf 12214255656) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 909815093511405600) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 8191210135125922136086) (lf 15369789637) (lf 15369789637)) (lf 3227975)) (node (node (lf 88859811084653856798556166) (lf 8412634126500250615852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 855771894291628040) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 891800692518862880) (lf 7315693645) (lf 7315693645)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p29253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf142c284671cd20f7e02e83de891709c40d1806b0916405618981d1045e3f1e7e3873a8def06cc2a1448b9ac6307c660812d1bba04c472985490072395406881a304e2085c02a806b10c63944800846d0dee3f7c7bc87f309b216143708e4f00ca0f841fd83db06e2393214fce311cc6370c7258c471af6334402a826500d6074410b80d1034200e4121822b0e7a1cec3f187f50dca1be43a68065014a0a7c2458eac8eb336bc5fa8db9195236d402a8271042e01a41218758a0270524808cfb1045d403e305825e9f633ec438a500d834601ac02a827105aa359c5ef8d63193a085c068831303a200e4121822f0e7a1cec3f187f50dca1be43a68065014a0a7c2458d928ecf1ee43b3500b9cba085c61b50099c460b546b847918ed21e42387c7f30e1d401e0d780c2a00b075c0fb500387da3e1a7b6cf6d045d400606c846d01491bf637e80a49fff05940a14871862621c27fec63b09213fee0368f7a9ff318dc311477b8ef61b827fbc05100de1b547ec4ff582ca07327f9c24105393fc61b584229ef33de40524fef84d63d6a7f6c77d0f1b1fd43c64feb80ea09dc0614fe981ba030a7f3c051014a1bdc3f986e100ca00147af4fe5854a030a7f1c05b04f2030a7f0c3fb091d3f7e0d1806b1fbd213e16a884e9fbf03a416a8f7a9fbb02bc1574fdb807202027ecc46900a20dac1f783c88df71bec05247258e4a01f237dc6fb1f220192380c70101491b4602886d09faf0a5414b89909f9f1bdc0524f5f9ebe07fa7d4cfcf01491cb67d4872c9fab0d6c1504fd3815602f47e8c6230c6a0aba7bccf7904053f3e37e87658f9e1d927e6c0eb059d3f2e3dc87409f9301640de811e9f8f1fd43b083469f83068c0358fc09f8b03ac7b04fc386260d1a3c2c7690f093f061a081430ece1ee438b47258e4a02927dfc6f901493dbe18980a51ede050a781c0a5092a3c0c37b4fbd84fa191a114c31304513d5602d8f549f7709ec1a94fb980da08a27dbc21f1f6b1cd43f64fb386660a4c1b1475b8ff61d6a7d8c7cf0e7d3ebe3d287690de93eb603e8fab8e823ea63dc86f29f4f037412b82a69f4b01c406e82571f1d3e8e3f4876e8da71b4c3d24fa184f208327cfc6931f3b1aec3f387fb0ff11cd63ed87349f17097c0fb46958ce6126c27585150d291b6e36d87ac9eab09e47aa47b58ff61ed2793c29906b91fa63f587e88dff1bfc05247a78ff61e9a39cc7391e4e0a723acc1d11f163d6a36fc35d0dbe1d627cdc1b706ad3e662d98ef29f2f036c7ac4f6180b206ec7b04f6d814a3db439d4f958fe61ce27c9c7e30e513e463f186e48c4318ec3104f7b80a602947bd811a9ecb1cec7bf829e8ddb1fd4376474b8e960a7a3dfc5770cc63d943df4f8f808a024a7c6c06d00aa07447c18f8b84561c9c7c4c7f50e753de67bc87289eef01547c147258dee1fcc37546d58f0a1b4e05286d50e011b2e392872d0d961b4c37087831eed1dfe37d80a48da3029437b86fb0d961b44370877f1eef3ddc0324f87814a0f2437d8f858fc61dfa7c1c1d103fd3e060c381cc9eff1fd43a64f7d850a016c1728f548e0b1f8c3824f7b8e0a3de63f186fa8e9f1b4c3a74f77800e0f227acc071030e3d627bac7cf0e293d9e7b387249ee71fcc3924f718fea1c423bdc7f30ef53dbe3888f6d8fea1be20afc07302bd3dae05582a69ed303ac08e47078e0e1f3c3954f678fe61b82381c7f50e053d9640287de9ec71b4c3964f6185ce04727afc72d014a1b4c37f4f5d803600bc0fb416380e6058a7adc1d103f9058e07981628e9702943a587f30ded3d6602180929eaf016c1428f5583ae08327a9c3090d411f6602d828503ae083a36cc6d90fb13d46039816286a3120c2a1434f86a202f41a74f4f817e0d4a7a6c39f0eaf14bc26346dd8dba1d5a0f1c1e103c619c234ac4b30f5a1a5436dc6db0fdd3d2e04384649e9304fc0bb46d78fd21b5c3b7835c9e8f0adc16746a38d120c243514f458d8a1a7a3b5cf1b00691b7e36f876a9e870a6450b4f4183b201140fb4f3f86be0b7479ec76b0ea320143a84f3b8ce61a5279cc5250d853cde08c82dc8f671c743d4c7eb0f511c6e3d988050e353cd629980870396064214dc6bb0ffa1b5c3e18576838b0a6c0e283629e6713c4798c6c70d3d3cbe3048525085a116a796c5830d82131a795c01b00620ec20edc1db1e5307641944eff86f23bfa1f8c3f118de0fb462e43f19e4a31cc1f88c5a9e4f1fcc3a5475f8fe61d7a792c40307d631821ebc05d07ad3c8e3e787069e4302d405d80349e3f19d42be8f1d8d761f0c3f587fc9e37076c0ee86709e33017423e83d69e2f017434f868707bd3c560d781cc9e27121c0614f1181e212a2787c52b08c13c3634386a49e1703ac0894f098a561192783c4f50d4d3c1606f82ae9e071fcc3cd4f0184fa18ca77fc07708fa10ca77ec6bb06ba1fe43fd876c9df707d40f680349df314cc3614ef78d761ecc40287f69deb077c11f4ef38ce61a4c2bb8ef18fce1f063fd87c09ddf0924776c6bb0e8e1f6c3ff4eeb8c2e3ba629586c29dcf19bc33381b5036e0c02772c0f101f6063a771c6730cfa139c34a4ee181f6057276fc66b0cce16ac2d2828704193b76339867f0d293b6e25084a300693b662fe82970c850c5635582b506760cb418a4ed7852e17f41244ed583f6087a348c6730d21) (ReplayFast.packedGroup 6 0x7f2040c069010108ae036822a828b01ac0a2414980d605221e4c057079101f6034807c883f01bc20f43c780ae0f1a1e6c05707990f2e02b83ca828f01ac0a3420180aa0802102c055040907fe02a81fe84070154101411b80a6046a20ec06f08391086037842080ff01a403f44b58cee12d225cc677097112de33b84b6896719dc259422f80da08ba211c06f08451a4e339869289fb1aa427e43198d560c6218bc6ab062d1a5e3398696896319dc258422d80da08b23e7c3331dad15f633a857c8aeb19d42ba45778cea15da3aac7eb0ea91f0e3f587c28f7b1fec3fc47938ff61e4a3a1c7fb0e851e2e3f98fce8eef1fcc3c547758eee1dd23a4c7770e911cde3bb87368e1b1ddc38647b18f7a1ec23d6c7bd0f591e663de87988f131ef43c4471f8f7a1c7a3e5c7db0f951e5e3ed87968f0f1f6c3c347c58fb61f12366c8050d991da63b487d28f771da43dd47a58ed21e923dcc7b90fa11ede3e787b68e471f3c39140158fea005235dc8030d751ff640086ba8ff31fe435d47f78fee1aea3f0c7ff0d751f7e3fe86ba8cc71f8433146cd8fbe198a00ac6cd00293b8618981a304da0d026fec0551fdd1c460cc87108e9b016c7d0443380ee10ca04dc0710135025e0388096841b016c106421580b60852108c05b0421083e02d820e8427016c109423f80ea08fa3a0c0751de90f6602e83d8824b0164092409580e20252049c07101250266038809882430164090411f80b2047a39dc0731dc10576039815c82b701cc0ad416180e605821edc05d07b50f7602e83dc8e731a1c7a2429f86f23c62052c29f014a40741a1cdf7188e04cc1a18d228e531ce41154343859a39d214ec6130d85029614f8343014a36e470b8e45198a01ac0d182710626074411787410f721c5c80a8e5d20321ca2052c267203a02946d78bf5195236d46d2821700d2090c0e8822b1eb60a72052cdfd014a1b9460f40a580d6099c02c831303a20294117873b0fea1d347ac82171f5a0b346808c8f04860a727acc267180640245d94dfd80d6099c7078c131bb232e418980d102d200e41218f588fc72f1c0b68bb28e8f06bc02c8f6886870a7c1a18db91c2e391403581a3062609c40e8822f0e821ee438b8e5d023a1ca66f190170e2301ac07381670285047602c81af023a038c7fa4343853e0d0c60f901d0dcb377409986e51a211be62b780348dcb0b3472346cf8fb61d1a1a1c29f203e1c441a18bf50c37369409983bf99ea0b346dd434383a20154036826700b2068c189822f0e761fd437c8761014a186c075811d037a0d0c1ad8e052002380a1a1c1a304ce0d0a052c26700da0744189822f0e761fd437c873d0fc61ca437286cf034601540738f7f02ce300c0688217007602947c1801500ca119c2c28365077e0f841ec8dfc8c37099c03681d1062608bc39d87f50e9a1be439e87e30e52068c02a8059178e3404068821706b602947c18fd508ce161431a861b1a7618cc05680bd1fe60472388c06d04ce01646098daf1bb2068c189835b0266342c075811d015640943fa87110e7608bc7c7800f1ffd40963b08342a0471814810c6c90ca13fd606d8ff51efd407e14f901d835e048e02c8122a037036c0e64ff381c6006c189806d04ce01c41178f7f0e7605943fa80930e9a3fca80cc059035e047280ac06b01c603ac0a1816d1a29404e2368e50a013032c121816920113eb67d682431995404607180eb1efe4036806816902ce323a806ccb102da3402804c06d062608bc3a087b90de63dfc001807c853b099c14e4fad8e761fd43a682671bd60a7606a835b05393ea611587410f721bcc7fa807c9eff01b40d183132022050a7adcf7f0e753d667d6822c8eb30b3468046f78c2e116a14fc29f0dee38c47318dc31c96311c6bd805504ca01ac0e881a1025a04c40948df71d5e348c06d8f590a920904758822b0e761fd437c90011d591c5603590128def0a7c7ad8e171c1e304c6d78d5d00da0c4c0d180e90e12402438a814902861bdc7d48dd88def059427c80d100a201b413380db1f1e1cec3fa86f90eb2029471f84670ded1d6639d87f50df21d627c7c06d00e208b41208f8e8e2b0c4c03682670e293ea60b38e69859a342a384c0e903460344028831300da099c80681490a6e38fc0968e691bb114de29b811b0e121d9c1a345378a6e3ea41a3500d80da1c5638a87cf0e7e08b40968129048237647cb8d0a9eb70a7c02a82711eb60b546a28d671ac601ac0d1831303a208bc39d87410fea1ee437c87610e2e40346cb90151aa20d6c1a150158346036c0d981cd00d605940c3814301ce339a806d0011b253d6e1388055201a2fd46dc8db51a8a085c03681d1025a3d6c6d2872902521f8c67a873d1f2e0904115500d84e201ac0d190152019405e1668d14a01b01c46b18c1f025a377406d81310252394c688818700863e5c04a8617091715341e2c54f0d850a7e14f83c50916385c7078c131b5e357465c826700da0c4c06881a30072090c116873b0e821fd43dc86f90de601f40b48dd90eb238fc734c549026238f23acc05104ce400471d448b85aa40346a243c5853e1d6414f806b03460f1470b8e0f1972099c18982431f8e08b21e2c1a300d60154138848b185639146b38cc50626074407480c7007208bc39e873b0fc61fd436787290df2005410280a506ca)) (q (ReplayFast.packedGroup 6 0x3e443798065091a1f6a5cdcf7f036203440e8826300da0ce47e28c6d0dd61b8466c824300721f6c03e87291c9e01942fd851f02de12341af8b9b173a3c6266cc1b103a2015466a8c9d034204c466b8cd91f070c341a94cd980da08bc7c48fbf08da152466c4f7f83a2098c7c18ccb04863dfc7ca822a9f0706c40e8826318da3dfc6478129170a32727bfc6e10dd6034412180390fb601f4727806502da123469a4c6d83a23dcc7ca87f783fa1fdc117474b8eb20d1411680150e9607440d88c6d059a332a3a5c0150eb21d2a636c0d104c601b412180391f511d2e0d8874a8eb331b46f58c6d002a0d143ac81291aa237ac7bcc2e71ed306ec0914f658b0a0f7a65cc1431f6208ba636c345045a00540d880db18da3e0468e81291ae206c465c82f3059d31b606d81b101a20154131806d039a14b40c380a51eca01146364f6581b600ec09481371b2a15242a78d931b2e1b0c0d2846d0dc6360c3bf83fb1a6f3e440324c6d81b6339c0988d370a9e34d43618c6d086a06840988d370a92153c69c86c308da11643c58d290f361fe27afc1a102623efc69b846d0a9234e2792c48506e20f6265cccb902490d1611683451e4a07441318bb3048608ac7e586f30fc63d6e1668c36868b0d146014db99b721cf21a2cea701b600540d8822d0e562f1c0228f5b0482025c61b843518ca0d145ef80a585ce02921a2c1b103a20154131806d034204ac633854918d211b437f878b1ec61e6c0fe849305a20d127adc1b103a2098c1158e4f0e7a3e4c0fe82d1186e0d146324c6d84ba025a1a2c63b18da0a241a2834c9eb30d9c1e44f258196036466a4ea781b231923f1cbb30fc63a9c5e34f198eea1aea77ac48501853b5e0d881cc9d4f00fc03e4e6383621caa727c2631eca08aa722c5f90f7938e604b8533031d385e3cd848e99a318243614cb981ea0b3a5c3c6131df11ec63d88662970b0b9c09147f785a21d7e186834c845b08b46ec8e3918251c461b883b48e131c44186834e86b301f47d5822a845b098c00a83591972090c0658c131c460b3465c80390362342c0b6807d0dd63e54116830d0e120d34056874b839a1c3e29681928e130b9c0948d5c8e071aec3ba835e86b300540d883590e56342c71182e71aba04a460946e786ee0dd433846e3808a09742c5c459012d12260d2878a8783011412e8609012d0d6600a8e23069e0d161648328848b0a241aa40a59ec203d4194834e802b02941688709002a1d2a081c16d060900563848cd1002a085c60f4015814a1c246688db5002a33047258c1f1c8e00e406581a300d6099402a81030e4e3d8c37686e70dfe0194722807f09123942081c1a304ca0b440fe8203001e07540e98e45068a0d641a18039019601ac5c28b8704ca01541e08fbf0efe1bb43818f711f2201f403f814500ca091428b81370fbe1ea4081849b070e12c21e0c03901962e145c383c10dc21b8c38786ed0e06051403e807f048a145c3fb810309361b342c58e56868b0b4401c80cb034601ac1328055068a1dfc37f8f910e9e019470b82a0868b00e4065826503460f04370875f06890f061e080649c8b05b41a14cd18e1207441328015014a0b446688ca9048608ac5fa873d042e36e67c98dfc99a307441328cd10e7a1cfc7c9876503fa085c62382650626068c1a34cd1845e08ac189824319a1005638480a5002a0b443a5ce631b72068c72283bd862609b40e88e40802b1c2405280151b6a307c3728265042e03441de81af1c96068c035805505a21cac688803b026e394c3a5876110011d2e02280db01a21d843bf87011f221e940328e170e96090404b84350926394270bc5bb1cad1d862a490131ca90f06233858507c20f041ee8e4e8e57061c80d43bd85fa358c0948343859a344200ac709014a00541a181d104ca0b441de821718062fd41ad83131dc208bc7c48760877b074413282d11bfa1c9c3958f890eca08bc1898da506b606741a2401583a201b4132805505a2385c6238dc3042e03446fe87271ec63e4c7c486e7045609047cb8d2301ce00ec00a8065026e3abc1de877f034a152475843bd87c20d9423383bd07ae3a9a70bc1d104ca0b4470b81af1dae085c5fa901b030e3fd40738bc69daf0744036826500aa37f43938f931f1208bc115831304822fd47cb80d119ea04dc6e68ed70efe06ac2a48dce9daf15246e5846d1b9d385e0e882651c2e085c5fa8313034639067e3822e9c2f07441328dfd0e4e3e24117822b062609045fa8d451f2e04a467a430581ce1fea17ec2fd0cd20c12384c0a505a236bc7188e0f1c2e0c4c13681a30e1232e41218fc704591c267188e0f1c2e02941688c130e12376471cc1331a160b3471147099b5e1c246ae81af203638e40c38d0a9c7336bc18981a30e1235740d7901b02ca09b40738e3902863f0438b82931f9608b271cc03b1b5e039c3848d5d035e034402881a304da0c4c03581650316050c3898f711f223efc08f806508ce00c407b83e107ae143c71c854308ee0fbc7204537835614da402c47b1fa51ca61318728900701547af480180aa3de23ffc4711fed1b2e02b86ca8ff709b47bf422980da08a23fcc0d31fc11fd623684948fe701bc7f847eb84e23f7a3edc0691fb51f4e1358f8c8fa31014792406580a201922bcc6750af115ee33a857a828701ac0a141fd80aa) (ReplayFast.packedGroup 6 0x744135831308ce354407487150a7713e42a144dd9bee04b46bd43bf84d6074402a83131eda08bc233873f1eea1d9477082d51aa204e46ca854309f215140a481470a1e038c0b28169093e044c0218c9c861f13e438a410380aa0744135853b061e02941878fa9077e3db408181bd09ba04cc29ece0308da3812081c467061e016429e81330206380c658846f00e20374703827d018514f6233830f00b234d426e846f1a763f2413e80291fd2404229dcd1d026637aa26ec70f1a690efe69181331bed0c3e1878d510266339a187c129025a3402073cbc71826005407383bf01be04a409b8dbb1a8a37342a48dcb1b9e0c3c0528dc2861f11b45be8b7b04d6074402a806d03561bfc37e8fcb0f721edc117822b061e090426e8fb11ba113760d586250b26163c2c8853b0a7a12743d884dc81cf00546098bc701ce3e343fd46458c8a0ab23fdc0df059a1fec0cb81af0366342c73a47fb839a059473a81d10ff6038c074811f1ae1342e13581d100aa0c4c7b6822f0e7e1d946338ccb85aa0d1a65cc0710325039e7c680e68e1f11b469c40e781be09ac0e8805501ce32e469181290e1e35ea65cc0df062608bc7c48fe100da04a47af8d3481cf011413581d100aa039c7d34c679b2611b46cb40e781be01b405e827d039a062c0738ead1a463acc09b846f1d5e153c2a486c31d62096c0d280970f1610d422c879b0ff23a7a073c1a31eda3fd40738fda978f304c13581d1002a319c5fa8f5b180606645e38ff3024e32e41824c679eb600546098c3717ea319406f826b03a201540368bc7199607340b2830504f602945ef81a10256319c2a48c6908da3f02665c197036206cc623900918d1304e00a8daf1826014471e8dd9019e04cc0968e231a1635740758fc51f9238c471f8ccb08da38ea1bec37d06f619c2665cdd903323db40078f6f02ca3e946654e3d98263e0471e8e229cd301b41368f6d0e02004c3c283c69c7b304c00a8e3d1cd140262368f6c9c7b037c0288daf01ce04a409b8e231aba38f478a81650a9238ec71f81a508da3dbc0528e309edf01b41368f6e9edb01b413683131ed9401e7b381fe9b731b9c1d8411d83a20c4c08e822f05a236e276bc1871dad40066018fff81ae3192182cc47060a2f1a7fbcdb9045d3fce5e381671805395e10d8e569fe33d9c0fe4fef89060f7a7c1c6ff1f963e0c1174fd388da1e2a665d00d059a3f4c6654fe19fc21c3e3878f149fc332740818ce69fbf06f40924fdb9a7611bc69a4fcf8c1217ca79ecf3d06b932e65ef8c371f8a3f3c5e3830d01ce32e27e0cfc11f7d3f562b185829fa705a46f54fcf837609ec173834c9f8f06640d08d508fef09ac0e8806d00aa1dfc37f8f931f961fda7e0c2a71f1209041154fb184fa0a9a7d6c059200d3ea60d181991bed3e8605e81cc9f2b183c3614f8f8a5e1b0a7c6c1b11eff09ec7bf4f8181a638ea7bfc35306aa3c6e15f83289e27183c77c4b9d837e2e72753c6331cbb15a42f9416f8c52030a00ac16f1cba05bc00a8e469cc71b9c1da4e4f8a361aea6f1c1ff00260f226d2c4870e51359e17c82f30ce134561328589185718e430f4b9d85123c4a5c0c5630be51bce2b485aa868b18142f9401582de36ec1a2816f002a30dc099812d1a3a35c41acc1bb068703ac08f422d86e2120c1eb416f802a05bc1168de31a2a30aa116cc2b202e06c40948b851acd05be0b78015045a0d0c37982651b6a32a40e88b8101aa05cc01f83588de72e743798133025a34447e28d628de709940e88da500721bca6d2c133059a323a5cecb9d183d3306221807e973b36946608127173936960e882650de62eca660cbb317be00fc7e28bc68de703540b4835984860d621a1c22d04ca05bc1a18db51952074412180cb04561cf47e58f910de62fd410b803900ca1f6c727848d1b950d0e116826500aa05bc00a83451982377406581b1183e085c1a18b851ac50d0e03581a10262394c66080391ca21d843c586e100ca101c72b422d9b5e08b4707416f802a05bc61583431bc63456099812d1a2a3f146b34c6d859219c21a1c0a51cc6359c0948d1482df00540b78c1f18da0d0a66cc0ad01560d4a636c0a50252358a12ec25d0d852e761668bc697370dc41d84b7f80660eca3f1c78b0e021b843c28b7e82df1f8c0b78217043231aa384cf1b03ed05be0b7870917ea04cc5c0c2cd19e91c260b780150e120b34099812d1ef2339a5bfc0650e57001c1e3416f802a05bc5fa8da503621cac67a80a5025235123f1c22d1b5d1d6626c811a8e1300541168345059a1c22394c2890c651c2638480ab178e049c5c28bde8e431c840e3470983a2098c384822b048207040228e3901251c260e882630e7a1cfc7c98f7503fa0b443848bc6868b08b400a816f068a085c0e88729059a402a3a5c37107bd1ca6131872904563f2c3798ea70fc51ca61218bb2868b085c601900b01b606c410b8ea71f02085c1a242e185c20ca41a943c185720ca21a2c0db0362098c03681cd178e062c1e080e7014a31943618bdf0a9e152c36381a118ce31a418584d108da0b447bd416f845a0744131806d002a0ce41a280d10eb21d2c5bf8b811962090c01c822b0e52393c7e586f30fb601f42fd851f02de1c0a3a5c759068a08b400a874b015a03440e8826317363a346658243007208ac727873d1f96))) (q (q (ReplayFast.packedGroup 6 0x361281ac6870d4140ce015820ca06319bc16750278a56409a817c07700e2182423046638cc61eb4258502d8c1a1b0a815c53308c140a62f985f50c0a18ca813c60f201940960388075201d407e27784c6a03701c40398531021e064a80cc6230f721bfa80bc07700ea029280ac01903ed404e80988230b662092809c5c10b9a2312808c70f0fbd403603b807108c13e763398f9d2017174c3494fc780ee006403a802b1f8d402624d84b29e6f01dc03985231ffd1a163428f36a003126427184b29fff127c2874ff78b9220aa7fac7e10f8a15d27f9c25f1fd302cc05382ae9fcb3a9c2f84fc7814a07da67ec5cd0b8a20a2656c07100e632966568ca485bb19fc16e4cd39a4a05b46694cad9f8e33f40b68cac9b431d6c3a94ca5994a368216ec2dd1e761b7636e87f09e7f0cb433f82b506763cfa7f0c6db09653f6e01480b102492df65be87de9a7734ec2584fc98ce61a443f38cf18f821ef432d8576994b33c40b98ca49f8f059c0b48c889f8b09fc0ef820e936709e47dc41e79366268c1c4899483cb07940f386709f8301b413186fe9f73075c1074fab9fda108a7d4c59307953e8e03784730f153e6e10e8e2a9f1b09c40d5877e9f07037c7c0c1b101853dfe29584510d853d7e06f81b301853d6e24283dc9e9b09dc1288f2d83b208fa78ac0311c063b6c0894ed78b96171456c4ecd8b7216fc2d98ad29d6717142be8eb19de21a4a757c33306bd3ab60268e629d3f10e421b8c8a9d1b0ccc14b8efc9ceb190472bc6d90fd93956649813118f539462fa860908650b7e06d8c9085b30b6432c82de9c9b090c03e8fab1f71392e0d080e90285391e13d83549c8301d414080c29c7f3bfc71ec6090bdd38ee29381929c0f03940748c7c9c0b013401a4e038ad637de34586709bd706d407981249bb3120c1ee4d5188fa3542158c0dd012d0aa615880ad0551374629980910329246648c833514bd373e2ae85768f7f15743df4dcb8a521b0a6e3c529098d370e3448db58d8a1a826ccc0ed02b5365e2638d958cd6160a6c5c49f1e9935fe14083549af713c46914d718d8a357630286c29aa30de41ec4d478d8a1b0a1dcc60d0ca10ebe1d7801f077135163f086d90c85350e1b983b09a771eb43fe4d398d8e1b0a691c523093e132268ec153078134463d387c10aea197c258444b8a360e342254d0b870a3cba680c49f0999339e3648558999719ac2c1804d06ea0ec2663c237065132c62b185ec98cf149421685089807149c6014c138e3e1ff2601c1530a152f1e1d28f2c97031eb43f78f3a96fb1ea42594b7b85020d4a2b3c5670aca00d23fdc49f0a111fde1518fe48df3145437c47f59f460d7a3d8c1cb0392030a3bdc7e91db91d8614b824a8e8f08dc2f7473f846e0c8a39ec2370e2b0ae4191470f8fd23cea37cc49b09f91b96140831f1f35186e02a87831f0a3d8c3bf800b03fd1646292850e8b170dc420883d68aaf162c0d085568b17162c6a181a91b8d162e0d381a30356351a2abc1a5034635fa2a9c6ed0ef914f606980c701a2331a29bc3c90ef60192281c1ad0396047226ec03d01a208742008064877f15a42f6434184ce0d6c37f876706810ef62968194860b06d4079815a84b7185c231411d8a061cea081c5570d7e154a073c0cd0082110c04040a58c0e2e0201dc15b02be03ec2844015802a039c7078c1f0dca391c1668c1f1a2204a409b8d631ca6395c6da80df0a9239540d28e510a9e3c5429687611a2200ec0c980d301be36d40358055014a392c361827104b61e2c370806507f63934023858a81cf005460980e70206018406780d3018e047470142e184d6074418982d51fed047666a8e8d023a364c09481311a6a3b347cb825b091504766e5826b014a04747564103820640040734103986e039c04e8c1304d607445fa810305c21d1c7e282d1077e311a170c0e7018a304c0e881031e2a059405283048207039c7ff8c030206039c609809d018a2f7c63280cd17663b5c17041039806039c6098015013a2f7c08181b105c309ac0e88c4706260b5472041039efe03140e881cd02ca0c12073cbc701ce186c0738bc71826040c00a41478ae21be2081c26b03a20154036814704f6040c0558197037606fc170812d18ce3f02170c27b00da14f47e04103828e040c170834304f609ac0e8805500da3f1c1de812d1b26319c6cb86ff0f161fdc7e5879b00c608ac3fa82410c6a0aa21dec27b04d6074402a806d0a7a3e0a170c10305c20c3e0758fc885c3051c13581d11f8e0b840e8826b00da015437f8fcb045e0c347dd42e184f60c3c0968d7105c20d52187c4671f8e09ec6a880e906a6150c186830e828f040c13581d100aa01b47d48147017a02ac26e80eb037a0ef47568eb108da1bfc3c58f631f961e6c11582410b2214dc6fe459180c60aac31a8494877b0ef429bc2d1024113760818147017e3ea413581d100aa13741898f6d045e1cf47c88f930a6e04b46c9846b1b161c3c7bb85910b0a00f41ef83711b051c3e10d8d988b2309ac7bb80650b0a0f841ee458f8b2e1674338453783a209ac189822f0e7e1d946658d50828f0d0c0a343bf862639020a3cfa904d6074402a806d09ba0c4c7b6814718ce03a409682d50e2a14dc702414783a209ac26e8313045e1cfc7ba8fa900aa3db423383bf0b1e070c29d81468b1f) (ReplayFast.packedGroup 6 0x75680481d49d9b364456a85d3133136462ea85d1139136361c6838b132534ce2d885c70b8a2b6a697cad51d9a2b4263bc1d903ed31ae03189d698c7127c2854c5f83723662611c5191e9130562b6803496d30da421b841c96cf0ca41ab48b181e63d82457c6090ade10ac2f64895854e1844157480f81be073415382af0f6f14b430ac6c918c9177613c820e84a7094c2d6c047012511662ff857485af19ec2ae90530d2503962ff8ef28023016400880e521362f82072c0e5002201641f790848023039416b83e907de0fd40088ec2876314bc26642d781ca004469742d38a2a126c25840118022177416b80e50b5a116409483e105a613c463987b70762428c6028549115e31c21d8c12907c20b4c26186c285a7009c00b83b507620b4c3db861520f61a6c27b47b78a9e301230ac05b18e618544518101101d18562c68c1488b3049c2d640118b5a049c00880e507da0fbc2ee87b70c2a2ee422c848a8c2b17741f080e507da0fbc013801707662ee40548017012e1854245401181ca0fbc2ee80112132152445883ed07de31ac63b843909b22252458c0790c123c3a3dbc3ef2131013e30383b2802303942ee8c5f019a01a41f6846b07de137c05d805b009e009c278909918322d9c5b4854918ee06a426c88b1002231e4631843309f217a429c8c230f6e09ac37e4c5f87c20fbc013807918be005c1d8909918c7153c7bf4c5f87c20b4c01380171e1e0ec236bc6d70d2d3166282815c8dcb0b443724c29895219c25d8c6670cde0c1a2eed07501cb16b4072812900ba01642ee46d3852e0ccc1b146458c8a0fec2008ec88c8b3aec2038ebe8bbb36342038d90853b149423040e580ba16b4072829d1802017402c812717b903260b980c8855b095404940c9819201fa14ec05d055a317414e88b10da63182156c05d0fa2316a072c05d18b603943e88c5c81cb017462d85ad00b22f7407283e1004e005c08c8127022e30042a6854f0a92317c36182ad0c2e18541d98d32855b11b402d805d182202e405482ad0bba09941398c290c8a318a2eecbb100b6017460880b9009e009437e877f1eea1d947c99097183a08fc18685e30bba3164631906520c62fcc18f8c4497630174036806f183a178c62c42ad817202a402e8017019a03645d88c29012e183c156509783a209ac6fe909704090a762a7854d07c213c414e8d3380ba34bc6278c5b07f23182697cbc518ae0f8c6394bc987f2316a5e2c3ed215120863f686968da7175c41045ad85ae0b345e286d30b5a2f22369cbc507de0fb45e744938da6124a5e2c05d213a34bc5e284071a65427616682d785ae42748578c38a13b0b5c1f7909c85af0174742805d05ae30d2857c3f51d2539f68578c3507fe39f2857c3f307ca30ca856c67d1e7542ae05c80b706a941d602e900907e241d41f58c72915f136445785d1116140261f99008a0eb01741f88c74a0130fbc1fa8ece9eef07444014ecb84d63dda632c6110d851b36632843d17690dbe0a9907486db145480442d780ba0fbc2038e8885a7009c00b83b50c260ec214ec027002e0ed414e83b083ab075420284071d95075676384091d91074e0ea81d30d9900462c982730efe3e141e6801106de0db47bd82d705a61a4436687e4a1530f9c6294da38aba15d2657c3e91d8516b61fa8d3c8b5316b433285a8994f329c6d1816d195d329e0b98167194d429e21685eca14b185c0488464a147009c00b860f0c1a0eca850c36b0839427e29186c2a13b017461a83ed187d14de00980050a6d426e02e805917ce0fb45ee509980ba30241f68c00a12f01742e183c318c142563068582a12718042be4cfb80b233ea2a9c55300fd31de1f783ed18ed424624c84b0a11f0a641b1508d97ae04ac5df508b987604bc5ec4cfb99f6422c5e08059024e2f62845c05917fa33ee67d812d0266338a67dccfb0252353208dc2050e0e046a407cef9101d42262928cd09bdf04b46f750878a4e054c0c7508587ea366a5fccbf904322fea6eac21b043a3752841c251054d420629386c2a0ff016c6828cf704362eea6f4cd19177e086c6834d6f80ba01646b78c35025a37a283ec05b00b20adc181507b80ba016c83cc5610b5541de2f485eb0b491b2e36581fea0eb0afc1925073836a047a838c527032941be29884c6a0db123c69bcd370f3d41ae24283d89bb7379410b8ddaa0d318bc833c5690b4939361b984328287078c10640038626090c83381430006003c72650678e2e3dd47e586f10452001403e506589f60522831c1ab04ea0d1a726c2631c99418602981a90dfd0e061c08670a0bf141477f464f84d60812325c64b0d7a193a82ec0f70249416e0d3811aa0b31da430f505783220ef40768f50a0ab016c107802b0185414e3f387c10ae91c6e38d817882fb01ec19b817ca0a314b42aa504f83623902824c337209141362168462a09715842c14d438b0601346a150498c0601ec3f087970899411e35f86bd084e1182822c397075200d20bec17d0f6612da821c60106660a4c1275041808e026a72ec07700ea397281fcc0d1c3e0fa4710503d8f921cdc10f47d78c3219042bb87c30fad401e8038064a077392466782431cc140e605a80b300ee01d43328687205140de28e810120013616246863e993f01dc03985270a19326e6c28c9f086e326a6c2c439087a)) (q (ReplayFast.packedGroup 6 0x116a59cc5330856116a58fd19f16722c7a0a6c14d0a1547b60f691eca3b347646925201865e0ccc53351fd9df647a48fe51ff8d16479c33851fd820a0b3a8fdc603049d47e656e85c1134147de4bf8987067626428f6c60d23da32c28fac293048d47ce18191f181ee19c28f7c3ed080e30d28f6c5f30c5608fa8f5c105006947a615d82bd0069479e16091e6a39f016c05c91cea3cf0b0c01a4e679cce313410b8e36a3cb0a1c10751e39cb23ae41898dd2a3c330fc8efce61042e38aa8eec5311db600d408384c8a3b347646be51db9cf2397c1ad8deca3b304a4625502b812240aa078c52d1a7103be07780f10ce1475e34385aaa3ab06c41a94a999532384c10d8c24a3a714cc12d51d194ae0cec5404ddb83a2376a8e7c059016e0d4c17e50498f62030c0429048a39b129c28551cb8cfa19ec5a04a99843208746064a89953213a45444a9995321394543511da2264472544c4e315114726241841696872cc42718b42a38f13b42758ac6940f13ac2738a06a38347148e051c3a386471627484e31595470e56384e51631470658b84e5158946fe33e8b44a37b19fc52b51bb802220ea8dcc1530a1d124e31d8492a36f02b40558354a36b0dc41ed51b38b6a2d7a8d8c5cb0b9a17144ce4b378936126459b51af8d16169a86cc67521b146861c691a09ea71b1c7a951ad8d9214b436151ab8f1a1e728d4cb4d234f1a1c8d2c6c709ea1a7a8d1c0af0a8546861c58abaa33f126c24e8b16a33b14c42644c158ad630528cdd135006946660a98324a32f0e642665195809a0ecc8c9c03303ed20864108576a3230a54112518f9f5e123a410c7c51041463618582cea3171f2439b8ed4a3130e2c57651878d8a3d4e3448f52a30b01248025183825235a26a3c60f1a8d46063a487c8a2eb45d41ae517f823235aa2cac1fb0b293bd602e8ef49fff14c40a98ffe881f1f1c3c4840ea2fb0df41ef517b891a11228bcc119052607ec6ab5177850e050a8bac6d90ee145b614986bb1dfa1d2419c916d049145ce1498ed4a2e3174c14c9096a2df0ce48b6c2270e2945ae14c89e48d4b0c243525169852a19028b3c5d3052a425a8b2c41b0df1458e09e8dc4a2c30c247a3515fa2aa011c0c9515da08a160a6bfc3291afe0c928adc2990c81456614b8640a2af075c2d55155831e064c06d80969bef15846fb5153852a09228a8c29306b9453e1638322a29b35cc61d812d1bd9452e33f867b14a9452608f82fca02319cc80851478362063a8a2c325064e01d4163514380e601d419342c7858a0b1c01a4cb980e632e28a0c3230bce19c289fc5ab0b4e44f624283d6a1bf184c86f513b827a13f289cc7cf0d9e1dc41ae40938086024a89bc2790c9144d6345856d0ce144ce1d58464a26319b4191512f870a1332896cef10d2144ae291849f098e348c1b9804b076544a6306904aa24f19ec5835125857e0d2419151238a46127c890c04d223f0124266511d9642145c576511b8c320a343265119857e0caa88bc6010f792ce624c8b389e9714cc7a551158a2a146c57a51138a2a146c57d5111809a0ed2688c38d1a21443e4ec81191421443606d8092a21714ac2a850f9a1f21f1a884c51b0fc13e662ae867b1f313ef67de8650a20f1a2c18151058a0e19c2881c0df1f420a9a69dc6771a75440627a8f44a1ff011404d50bd8a4e42f21c0c37f070143f63628646a1f73bb41264a91808a0252493ca910a3e249a87cc7ad097143de33e8a9ea1eb129c0ac850aa1e70afc1a58322a1e30c8c0db815ca1df1a1c2d750ed8bae16fc4e250eb817e0d52874c0111121439e14081b706a543662fc90d8a1cb00bc7a850e3896e43863d687c69def3bdc37c50df8742412a86ec1b501e6057286dc5c50c8143662e290d78f7a43563f386968fa315843e850d3841a16a23e8c6870b4907560ea87d0a1a334443f350cf82021a52866c6c90aa9432e27a8550a193013423250c787461192836c1ad0185351614c8d448f67004440441778f6605da440c011110105f628e817ca0af034c83650498a5a415a001c26700053dbe28f90489edb068c7b74ddb83463db216bc5b305ad37566ea8dda9f1b01547c64fc384da3f0a3ffc0d30ffd308e1988c22978b0fd45e25065834a4192826c52520993ea623c8fa89daf16cc76b4cc1819a33027c1c27b1f0508a61368228a17f11c43f9501f8a52407a84cc527217d07860f0909896d311a45b44c5983723162129c0dd04a5032601f80c8a14b14cc852502f8a5640ba862c1af023d41ce0799072a18706fc12247db818e1f6a783c6c71e0d32c63038cb0823b06e408e474184fe1d02860c5930d95197e32f84fca17f054c28650bd82a6142c3378328a177121c85cc283018542de241858aa16b1b6c77150b389de1542858c7e90d2542be0eb820ca15313bc851c49f1b8d42762db86011b9d426e13c82128e6708846e787c10e65426617182108a6f075c10842018a6e0802728ce510bdd425e3218e570d2d421606886caa0f719bc1814dc585720c92365c5370d95193e0e8864e923324641968331124d24a619683311251334e6698dc4a0eb14a4264505381be040a6c8c5c71b21402634583da9eff171c2dd85d116a93d861f786449e931a2c2b085a487e30fc42dc85d313350fc64cf85bd15b507560ea83f08fa3075463987d118e9) (ReplayFast.packedGroup 6 0x2f141958866911702d405885428efb217444588ad0b0a01c403a8073175a2edc5fb8c2106262f743be8f711c9605b41668bcc97bb01dc634836b08e20f241f68c70975b136445b48ad80ee311c0388bad0d0e00b400c91a71e660ed45e28c4308ba21fe21e887e91171a1c05a80b300ee01d401586a10d7a1b1475390d290bb1a1c05980a700e2006403a802b06121a8435e86c5055e3e2a42dc6bd04bd20a641488cc878301d403983c090533fdc471481b903620a4477484f816602c403a807305ca2d9a414c68710521a8435e8e5c90530c2434380b3005608342d5866d016600ac1068c1100e62fcc03a8c1d016200a41948125069a2f746228313109d206e42e90271052216c2db85b5115a206a42dc88b016600ac411820f182207ec184885a90534ae42db85b110514ae646485bd1045409e46685b7105522b60168019204e105c95c8414911701d403b80b5016640e435086bd0d8a3f9242ec8d910ba231441285cf082e222a42ec825118a02c401485c911ae047c4568c3517ba046434d927910b94b363098582885310a4119914ea33f0e648cf4429806a05648a2425b873210a412d4425884a14fc28452cb81ba0252964cc0700921a0a963c551258b1b0432350db8bf2436a8c0c601049e46042bd4eb38bf23aca961c1d924d52bbe2fc85fb15dd1fd633f87f4a5833d7c32352bf8d160c1a941c60b228315a42f74683846e08f40fb45958d061652324d2832136192208ec321023a450262fc6ab065a3bf22c8c59118be14225bfc01d16fd0bc6178820ca57b0ccc1ae4f5f890e3d7a95dc42d2131486e0dc921aa4bb07ec92e52b9876e13bc1d952b792de0a6450552b5893e4a1a959c5210a5a0572938c53124e14ac65af8e72a55f012c2635105a20a0ca2956c67f201531663058237064e0c8c33680f918b217ca8e9c56923a52cfe29884cc82e7189c1df416782e6059c6504b2d967e138c59652ab84e2080a954c4290705430623c90c0a54f031c03252a5833a035c38052a38d0607ec92c52a1862a0cec36f4e578a5e133a67fc38908b133de33b851d0f7933ce6798c8c99db33b46404cf399fe05a46794ced99da05a467b4b5fa5422d7c4e489d30b62273a321ce570c854a8694f92a1138e16e44e252a18b6617144e6529f8b8217342e98b5296bf2d7c5ac85bd16a92d7e2db85c916bd422e2e78b58a06740cc0614cbb842e32ea6a9d08b0272354a0f1c213041e0bb40f1529d805a0eca11cc631047217ba0f2c1e5047d11fe23f85051c994a6e0db831f00754a661b58471079128de33f867d146d499e00d9298809f00c400d8609009d0c5e15a8316977f06f40914887a4ce221c5df529980620eca170cc8918f631f464082e119050a8613182a0a52f182c07852958d8e1562949c1df04fe0832948c1af031d4a3e23e837907bd4a36006801310054a2e13e8fdd1e0149963039264a51311ec3125287885a1642942c0eb02414a0e1438212a50313ac28e90108db71b6c856527f88d2124293ec5290d9242ca93dc51d020212e293cc3091b693f262e285f90cea3f2432a8653053549de0878f46a4eb043c69152738a5e1192938cedb098d49be2188508a4db0cc43de526b809a2f8a8efca9923bd42161329084a2fb06b40ad4ffd81b23ff237dc0510df507860f083df22fa00cc17682109c7f0de471f856907bd49a6238836b078d1d660d48758a4cf04cc0968ce0a4cb158c2f74c638a46318a73cce2705aa39e2931c0d100c9498619e835c9bdf15a43a34d759aea37bc61e525f883617b292ec2b505b53c7678e84589caf395c349525b8252049c6044fe180b601645e98d4902660b3466f46919fc21a4292cc2b506760b6a92bc2bf0e7d4956345907ca3af158402e805b23ad1d1e3058746a4a70e9482552218b424792865c52b21953f0e0d18fc2a3a7181491051cd8122474a8dcc52723714136304904ca18b149c8e64f1581d64312734c0331e2920160d18e6888bf09d44024341833a0d0222ec45f0d82117288bc675222d33c633a8cf0a4a3145c3ef524f80963cac089524d8f8215f2925c7690c49492614c8efc857b0af416747f58fea1a4a7afc27d1ebd347e68f8c3b025235ca923c04700960632922c07100ee118a921c07300ee143a920c47309f6428291fc2e90ce148f6333866901f948ee2b2839d0b05000e0658002910f04cc0938bd689db139c27688868b3f167c33844b7893612da91cc68b0b5548de0d68f50a46b0b0c7a85203a4062ab2919c035029e45128fec1f523f948c60bf922f9b8a06c46bf521f832a0644082921ea45b0adc701522b85de19c2914c62b24221932913c60d2359489635486ab14f1488e2518efaa443189c2f7521f80e600d290ec07300ea0ca2872d0e5047d2f8e03b8be2a43706fc1925219829e04140c95217814e02cc1535215853e16a2909c5d70b7e27428e6c151239933060608cc0a42309dc13e85eea41f0a4c112520d817a3daa905c32d13c5354e0968d729a07158c3068ce9809a160a660c0af054d01060208cc0980f0ae41674be386e600d25e5cbe31a062f2c0968ce897c7301c5f181331aa5301e0938129180d48261bf8432a40f0c0c17f81bb023d47d619991f4a2a30ccc8a851a38156468a902c285041d480e541833b14b1435e33990d6a3db158c8f6519f8852)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef61328055203122c62c48c47177914060508c910f9a32344588c690a023222634c1ab034632542828c7c916318e477f8435092234543d1c7b90f45140664887cd191a0de402e8197004222c463e81a1034a31ec64a8501251e047c091801b0ad247fa458c505192a06a463d88b1190d165e648858504ca311c010828d1fce11ac237846d191a326464a805d05e631fc0708b9d191204b463d81bd0b2e0a7a623c0010016401a179c5850366120c02e85a11902325c1328219004218c40618c91173e101c5378c8f05e60a7a537c06f08d23f9a179cc9719222e7c20385a1190208642c281b305e632242cb8c7b14de0b5464592ab1ece13722cbc3d1004208642cb858500ba311c16892ab1ee61b840328037023e03dc8ff42f3836615248d184190a0229bc2c782f3024529be2d08c81192e01740108f5f190a08642cb859d14de417c2f48c6905c129be02e8c9700423d7c64285970b3a10d4648863d14de31a60d9828906aa0d4c15f86710a020d42537d0b7036629bc63e905f18d231c2537cc89216e06cc09e8c7118d2311c31385e9190644641898a6e98e339545cf4c69845a165c02e837300ee0e8c1cf8c4723fe03dc28084a8988f049482e80f50b1d308664b87cd8f9a08745cf47cd8b0e0fb4134863b08d61f341e48c1f8f061ee431147cd8c7609a42c3846b183e1f343114c1f800e03641f68f9100ca2e7a60ec1970245306e60d8c5507de3b0260dc3e307d231ba608c0490225302e30085ff140929fe5538a7f067629525fcca51154a0cec53e4bf793e2276419d89e297e737b45fe81311a992fc676e8a5097d704c409b813919b90536293814c97cb14cc22d4bdf9d3e34aa21ecbdf1a6a10f46484bdf888610dc6474bdd81a634dc5e64bd5809a0eda438c437179a21c43ce4bcd886e49fa5dec27304363f9a5dccfaf09212ea619481b706452e965dc8bbd175208645d24bbd8436087465a4bb9999232ec5dc4bb7953247825d6cdd517f230225d3c66d0bce2d9a412cde9104a2f3c10b8d0e974703e40ad4825904a08645de49359746253427489349747139427189329743290c53a833b15392b9e53b8a4906762a7a480c6030499233630292288d4f1b1430286c31f7a191c31388cd0d4e1a7c33381e30d1219a44648dd90c52430c29080f10a8606e490d8a8f15ba28ec5368941159e0cec09f85571b91239e5478335065a2452471c6ab14d905d60ba904291bf17fc4f948d986660cd448048c98d8a181432386271bb2232246bc3ef07c6315a464c60511920752469cd43075d233630288c98d8a151436148c58a3a147c57348ad8d9e092a455c07100e638ea452c07523a62292411c49909c212ca010d0170042208a445c49b020212ca010d01700ea474c01048778d92372a438c78d083d21ae2778ce690b70e946ca901e905301d490e866d23a620a242cc4ef20e9008680980209047008442c88230ba6232242cccfd004120ae30786468043008405a802d07be205c7e348258436087468348198a421b0a40bc60b1cb9204e30b8ef8900f19a433685a48de717f474646d59bce04b46b646458252346a2abcdc10b1a36aa178c3f50c890086178882b0042155c34480b3014e01c403a927906120abc42d86a08aaf20cc0108689016a02cc0538077003201d401582a724f20c2435091df03ee1af41078ea71e91008601085570782205a2abc021115a14444038813103202cc058830d06760d342ab82cd1959155e05880a703991446166852d197100861e080b30162008405a80a72066144444588250aae1bcc46f4557911601dc0398585103619ac4144511804201dc01580730aae14443358edf1051155e01080b1016a029c0599033043623141aa807700ea01cc2ab8da71c1e383427d886b10ee0cec42c4557804202c405a80a7016640cc10d88c51fb601cc1aa855700a201dc038806710e236bc6d68ca11a8236ac23983f5018e136413686d524d121c67ed80b301620d5410d8021016a029c819807710e238c46ad8e2f09f6136445548c5816602c41aa807500e6384471a88711b6122b601080b1016a029c0599033115a40e435048ad8166029c36282af23be20ca415c8ad10551df605980b10ef922b603a9017119a16dc2e488d923a6238a178d01705e1225603a80731e3521fe0b68caa909f329c679482580ee01cc333881b8a42143a3bec3c106a50cae44a864685e30cac178877d118a23648c388d70b9220923bec32b11a616dc2d8882b0d1249e4473432b85e2206c3be80b300560854058807500e6302c5f588290cda2d9c607832b10e120a605a80b300ee01d4814477d8b1a237a178c0b3016201d4039877d05e219a43458b6685e3419c43f86f30efa02cc01582f1109e20a243fc77d016602c403a807310fe19b45b3927911dd21fe3be80b3005616ac17885ab0efa213c6da88ee905302d4059807700ea3a9c35e86a11051219e2b4923890bb13141da477d8b0a206c03b807100ce01d403988ef10ba3f6c45688670aae1df45d08bd517ca2f7c136847706d62f8402b80cd2005219e456888b1e6e219c5d1807500ee307c0388ba7005a00648d383b510fe306a5d1c88b1e6e01dc038802d003201cc1898ba317ea469c1da8bf110ff11745e2887e90cf222c79b8077005a006403a8073234e14841da850f0cde) (ReplayFast.packedGroup 6 0x1b44640806b01ee03d405181970a7616142c78c8d192e376c8148c831ab617a464a8c8f08ee13ec65d5029814607441898ecb204f1c9c803cf89045d376e10d8b9e8a77384474f80f318fa1b4464080311fee14ec6ed8c8e8a7700c470890071bd2323474f80f318fa01ac05181a30da2320402a8ff70e021e441b581970a76108a803ce111d3e03cc63e806b0146068c3688c8100aa00c47fb87010f2232548038c8f09f6404e211836b2005401e63e8ddb80aa17a46ed8c82a00737a46464ff79bd23fbe6508c8c9c23384474fc0d31921384664c8cc901e631f403580a303461b44640805519e61bfc3dc8e11192a3a7c7e3c589192d3a7e05192889c2333cc0188fef191a321c5df86d11902164c02a80f318fa01ac05181a30dfe3d8c07b80f500360b44177864f0ce2320c6558c850ac61a0c7a64cf388f211d4646928f191d33260cb8cc90d16048a664c0f701ea15a433846d199e63a7a2d1c59b0b4619c2135c353193211e42c2806b192e0fd460e86d081470984017826b041a332464c8fc7191a09ac05180e3032e0b441618ff70b0a18bc1a98c9701ee129c63d8543192a1d6438587851c220fb46484ff784d609847f3c02f041d33261358261005e083413a8cc919113f6e0188fda9f8f09ac7e38e0704d600c413a8c991fb716846f44cc9999209aa7e3c26b04c23a7e017820c8b3f419464743538b32167a135cc8104d6320c1388c891f8e0c7c1a982731932065c74f8c951adb35b425385429d3f32041358c8304e632642f48c8f04e232247e3831f18fa0c341328c8500520d4c5cf80231f0631fc64880a301c613ec83287190f22108c210836b1d3e32342c5813919253f1e640819704e232241358b7b19050d4e6408271191209840cb835304e632642408c8f090a32341b58487192a09ac64182711912028c071830d063e31f427d90650e321e44211475f8ebe41925c2c1971caa2e146434fc3832e047a7c5c11f18f53df60eb8c809b4f067c6d34ded8b1209cc10d81ff0e5e1da46f6426f805e065c6d5846f01a616140298f7d1f1632040ef8c83192e01b4137863720313e2e7be8f8b00da07646414f8b84e6014c23780d3039e065c3bf8f93040a0b547238c889efb00ac01281a90336069c64a8c7f1912120c7c14f77842e498a71dc2c301ee48aa71ac2891c0b065c1aa445f936632020cbcb9f032e32440dec407192d065e648819708da325471d8b9e832f2e7c7028c7f032e01ac63e81b51d4d065e64880d3037a117c6408197192e086c71a8fe69ecf1e942474e059922034c0de845f1902065c0d681b1173e31f4644806b04e23d9c7f340d381a62e7a0decb9f0b0a06f4646845f1902065c05f8f771c0a0f646a88371191e322c037803d1ece1bea7bbc45f190238d61388e351911381670281bd191a117c64081970822325c645821b116200f464c86fb1dbb01b40378c830bd2323a0dec45f19023b7463d81bb191209c464881af18fe035c5cf83ef08d63ddc2c981bd19313dde3658f678436325a0decc911dba31ec0d78c7f01ae06d463e806b032e117c64080550376322413881bd192a2e7c1f78da70c6a02fc05e85850c653b7676e8f1b98fe3c0e0968b9e9dbb3244235845f190206b40d981b1173e31f464a8c8901a613643f54e35836206ec71a4ea7825a31ea746c32d254122c610d8273116138ee0de81b31c6b31ec718c12d18fd38be2038e309bcf1b04328445f9bce117a703ccc91911117e7038c9908be2e7a703cc7b017a075c106922105a232345cf812d18fe06b40d98e07192a38bc3ac4e3188da1bea717c70b0f0a075c10792210b0a323464b847707ea38426f3c0bd1bce321a702cc931caa04e40d78c7e8c4714a4266445f992e321c6ca80bd08be32043118c7b1bcf0bac6f3445f8b12086c139819708be31ec0d78c7f019e3814458445f84e6065c0968c7f035a06cc0d88c7d192a322403582d50406200439780d10ed2117c6424623825a31fc029862301a63242708c4d90795188e0d88c8904ea06cc64a847b035a31f40358197017a1bf438087650ed23844311858504263f141688fc31905384605e86351e0a321431d8c909c1f003464183cd0b0a3f12706c2d10419187602e802101863904142827b1906320430e8c849c0b101c6484ded84e6119c3114de9890a0f7a100c3f5043616341004de7841a00bc0904dd5990e0bac7aa4dcb81be3eb26a0c4691a8137261f0840107b20dc46454dc18b0a324408dc27f190601b413c8c85050e3264029826101b211bc31d9018801f069c02982d500121dfc7bd8f93001e0812004c0090016046a6d8cd95193136be07a91f09b5b04b46d5c12518f5369e2368f029b2b11bc64847a38f46187a6b6c1bf1ab717a440dc81b0a8535366408f7d190d35061b4841e9a6f163464b4d35833a099c3c542f380da09b43bf409f813e0284235846908da11bc6468c8f192a326403b928f1ebe0bcc6424d2b8dce381268dc0ad015e18ca68ac1b1101d343e06980649a0f036431e849499fb0fbc5cf4cf385d6321a66ec277210533261728c869977015438088030f22004c2114cad80da3dda655cc211921329e06c8273042e0fbc8604ca188d63242638c0d9192118762c482191d961cbc3b486390b12099430e4c698c72162410c8265177a002c0ff90590e5d)) (q (ReplayFast.packedGroup 6 0xb548618c8885f300c41ef809d05a203d463d8031005e03042338483090a085464a8c91193232040d480d307b60f8417c8b9e813b03d463d80530146038c018809d08ce120c23e8485192a323c6488c99035201bc06987011ef61e942688c930a060f6c1f084111916325c31b8bcc8a0702742418c9501ea31ec23381a91922034c051847d191e01bc02986ff0f72121464c85851ff2325a04ec031013a0f5a117c2291915080e2378fdb1931066610b8f77000a07f204ec3e101ea31ec2818c890a76027405081a1033231f464280f901f62e7c1178c81042e32440cc8c85014600c41ef85850b1e080c64c872f0c7618763d28494845f0a14117453b8a0632241f080f518f6028c018802300520f7c5cf85851caa04b42c58c7f190e322c6488c971f0600f4069809f190a137431e821d19021bec2d082e50c962182281c3e101ea31ec05180310046069c1ef8585173e3954096858b18fe322c6488c97013e00f4069819909ba3214640863d043a168437d864b104d137610d8c471001066607a8c7b00a6028c01884dd04f209ec13b8c811912320c0d3806d03323a7c3bf45018e0e193a26ec0f518f6008c014819705c31374061422f8052008c0cb80c301ea31ec01781a90336068464a8c7f18fa140c07c85a3041d050607a8c7b0052065c0a08c85045e32041708fe309bb037c78d4347805e3832170c141190a08bc640827901ea31ec0d3806d00a6028c01784670906121437e86ff192a32643b287b920c60b443128585042908be07a8c7b034e01b402980a305aa08bc2338483090a1bf464a8c990eca418a0a0c0f518f6069c0368053014600c41708c8f0282320416a834703321dfc2348c90868f119c24184851f82325423a8c988283050463e80fb01f203d463d81a700a600bc2d183470182119c2418485042a3f0464a8c9905a211d63b39062868f050463e80f901f6168c23a42e1828231f407d80f9006211f4170850119010b8623e822f81ea31ec0d380a300620b540cc8763068d06667c98f650c9d050607a8c7b034e0ce411380e3027a05040a484f9045e0664640836905c108be241847d192a13ec6474199814603d463d81a700a6089c0cc8fc10f7200c41178c9908ea16146158c9688eb00c41ef426b85a208420ccc03108ce0664117c5a107bd06662338c9908ea38fc647414181ea31ec0d3806d00a6028c7ba86fd02820664640422989ba325a0ccc46700620f7c2d08db082831c5c3b38fcb0e263e4c0e882d5045207f41498ee081eb00c407a8c991992400c0a080f519320a1c64081990506320c0e880a304fa32141b48d3703fd06660a080f519320a1c64080f318fa0a24644828319060c4c0e880a3204d03d60a080f5190a09dc13c8c83190208bc39381990b0a10847654199828203d46428279190201540cc80f318fa01ac051822f19e63a7c7df422f81e631f40a080f5190a09ec644827719060c4c13c8c8103a2028c80340f58282030407b80f5006208bc640826b191a14062d183de84d708bc6408c71173e107c64380f318fa03d407b80a3005e0bac1358210883f087464b43698432325a17cc8b1192d08be6ca819918e231a464b41998282030405680f318fa008c01481a50332068c64a8c7f19122e747c1828519322e7c6428c81045e32346538c90845f065c30e8c96828300c40118029032e1b446408369018603140a08c99045e323c17c8c8d083e31fc6e58c850a760f5c1f08501192d14ee0148023032e0da4061841f18fe0b7c0a08c991b96321431d846f018a1b4464080f318fa01ac29d8bbc883f050464c8d9501e631f40cc853b028232640148023032e0da406180c50da2320402a806b0146107a29dc14119321b447e38c8085f3050464c861f0052008c0cb8369018603143688c8100aa03cc63e806b0146164c23c82f918fe066420fc6ff0f72189217cc0c505be33f48608b9e845f08bc6468141193211d420d861f0052008c0cb83690186031429d8c890da232040798c7d01ee028c071803107be16143af881b192908be0a08c990da232042c98c1c8283187c0148023032e0da406180c50a7632243688c8100aa03cc63e806b01ee03d40518031083e323c65d82f91fee19c42f38ba719060b440e88dfd0e4e3e4c7c4878d0efe08bc0a08b8485f3065c29d8c8905f20d5265dc19701e603d407b853b1912107c64785850b1e3074646441f8bca17a420f8670983b187c0148023032e0da406180c50a7632243688c8101e631f40518471183a066463f82df19fa1b2c5cf4c1d80d620041688f688ebf015403581a510021bf41688f750ebd2e162b490128c3f1b4464084219bb6325a20fc2f916cd0da674f853b19120da464382e718390da623380af0da2320402a80f318fa01ac05186ff0e021ee43c887f319320da423e8c8d0b2632ac7e88c8486d303cc63e806b0146119c3688c8100aa1c043c887f30a7632246478c9908ce01ac05180550e021e443bf8f850dfe1ee4658836909f632542418c8d1922164c1b5861f0792123420f436988ce00c400d842308420dac1b48435191a322c1d98411170a2e7a3f9c467090a121c2408c8d192a1fcc647453b8da2320402a80f318fa01ac05181a31c223a7c29d8467090a121c2408701191a325464787910fe713ec3f9453b9c223a7c0798c7d0346) (ReplayFast.packedGroup 6 0x12146468fd90f063d8c7c2806f090e325423380d304fa080464082159baa31ec108c80f1c6108065cf81971f1a08041508c88840700d40e9c37106f2322c64783f9179906f636492c48293099423583ed0b1a341c3cf8f851f26378a0a0c46b07c63d6207cc1970906050413c80f920a905062418c8507be0504649840501a600cc1b2837106f2322c647846923ca326431d88708283120c85b81bd19160f7c947803d005a323c64b8141190a087431e8bdc8283065c7f180f9a13603d606f8c7f190e0bac75340a384ca00240cb8f911f26066472a82d10249027610b826518e216145378c8f0b2e325a009c0091f8500360cf8fa2801302746468ca1192200240518c7e801302746468013190233f40148023001a32640048c951ebe321407a8b9f1a6e421207ac00d1932004c6408009192a008c01480a318fe3d7c5cf82171909028e07a8f0318f5003607a8c7b1e3603e40a48c85192200340098c8101460274646859301be33f41578fa90c6a307a07cc00d0026320404e8c8d01ea31ec0518e9f01f232642c9800f191209ec17c40f9801a004c64080f518f6028c07182890506322464181a705aa3fea009c009192a03e413f8c8300da028c13c8c8518e203d463d8053050a32240d387010f22004c06081970a85004e0098c7d013a323427c8505217e323a07cc00d1922027464680f518f6038c0178b9f07de3f9c2c283cb0f023c8c10682d120b6381a006c009192a027464680f518f6134c6498b9f025a080a004c02f001232040a082851c1a00246408141050a03d463d81a9013a323426c801318fa03ec07c80a301c600bc3ac870b0f0a3a7c7bd806d00de00346418c8f079a161410a85eb05ee19c20a0cc89013a323407180f518f605043ac870b0f0a1c140048c810352136402980a31d3e3dec1798e0e8283002464082d101ea31ec0d4802f04223704106400981ea31ec00482d502823222004c09d191a074c64c859301ea31ec0d484d90146038c74f80091ef505060a08c85013a32340e98c990b2609ac0cb82a185a20d52135c09d191a03d463d80e304ee09ec6418c8905aa14043ac41d39dba3a7c07a8c7b0352027464684d90146038c7bd82d105aa38d4644414182822e7a0a4c09d195632320a0cc7101ea31ec0d4809d191a136405182171a6e186c94683cc8027027464680f518f6014c051806b0342050464081d3190a0d1c63885850292325426c84770e021e141e6801306d2200a0a4c09d191a32841508c890052074c642826b0046065c6388423018603d463d81a100d6014c05180e31f7e3dc417082d106ae0c3426d814885c301ac0a08c8101ea31ec0d081d3190a31c41a3858501460da440042a183a632140a08c8101ea31ec16a82a083a7074c64c80f518f6008c014819704fa3a7c170842383a6326407a8c7b034201ac04e8c8d00a6028c2338481090e1c046478c9519221e14211434783a6326407a8c7b034201ac04e8c8d00a6028c6428c710a761c043c283470902121c6478c951922108e1b584d919fa0f1a1a3cc8501ea31ec0a08c81068e0b5464482d104d604f4018801b004600a40cb842301ea31ec0cb813d03a63264642826b068e0b440a08c8105aa32242d28c9518e20684051806b00a614ec7df8f7101c6065c1ab85e9061a167a2d2c029004600c400d8357058e35b4194453b81ea31ec0a08c81068e0b5464482d1190a09ac0e98c99027a027464680310036008c014819708e2323c2f4842386ae0b1c5b34347813a32346508c850542322463881d3193203d463d81a100d6027464680a301c63dec26c84d3192a324c6d286050a8e1942150c26b18e2074c64c8141190203d463d81a100d6027464680530146008c0148197068e3efc3f582a10f1a13646418c950fe6030c2f48c8f06d6108c26dc4f923450d1e04e8fee84d731c40e98c990282320407a8c7b013a323414482831912320c16a8ca10541074e04e8c8d05f2074c0a08c8101ea31ec13d8c8905aa3a7c13541d39d3e074a17cccab1909074e07a8c7b0282320413582d51912074c702426b813a323423c80f518f60684051806b00a61c043c286ff1ec6050464085931002081400983c900c62e7a0e9c09d191a11e40a08c810b2603d409e8c7b034201ac02980a301c62dac5b682d1058603f424b8e9f0dfe1c047bd88011ec61e1426d8cab040a004c0e983c90e62324403183ed04490506017814104d631c42ee8c8484d704f40a082f9005e0d1c13f828504f2320c6448c8504d60a821a3c1411fcd0be604e8c8d01ea008c014802f032e119c23c847719323254143821501860b0c07e84a723450a8604e8c8d01ea31ec03581a101c6028c7bd84d31926136464a805306260d04101c54918fd050604e8c8d194203d404e813d02820a1c74f859918f606840358c8d00a6028c07180310036008c014802f032e1bf479183470eb232542438543094e47fc1064141a47a201c2d2866b01f9027604e80f518f6045407a8c7b013a050464082d519122e7c10182f90b0a0b44051819706aa09ec1408c85190631c410b8cac82832e7c10182f9013a0b4407a8c7b00a600bc2d0874d2526083464c8c97190a320c142863918e2087464481a702823f0419d874f0541140e648846d1929080e04e82d101ea31ec648846f08da326464a82031902))) (q (q (ReplayFast.packedGroup 6 0x37ba0b7c62b02dd0bce1c6845885db0eac1d842e18cb63bca16fc6bf08c90b5632b86530a3a2df2150c5cd0c020a4c2bb88210f921dd439b8fb30272089213fce7b1c920c4c6df42738cfa2cea137d1750c81099628e826484d70a5c95e426582022df212dcbe70c6e2fa2117c2bf246908a668f822919c604dc5ec4229826204ac5e04215a3ca17ba108c0bd041d080e60d83fb18b908066a98bf283ff0cdc301807b0a3e43ea0fec39f1cad077e0a7812483a7186493241d189c2065a0cdc3850af9066671c818c832f12641c6851b096105162e5857c82830ccc88b4125803604148aa411b8c1608dc2f94117a09a0e6408ac0350ae208f407ac42d1f9d03861e0825b03de07a401a40d38d7a116a051c6172055028623681ab0f15027e1448f80800f11b4066843909f6051438c8f750f221bc420e800700fd017e06b8fd2806f34bc76b8d3315bd004e31984810be5002e21380098c120efa000c01318f62e7c0008e30800b09441544001806e037c642800104ce32241328d4c8003004c63d8037173e046c0008c91006e02a404f80e0800300046a68421002631ec01b80a9173e00240968c7f05be002c37080a1191600143978f931ec61e1402f806d00de320c9618c8e80bf2e7c01b801318f604b463f82df0142322c72a80c500a21dfc8308117192a42dc64683ef0e560742002c421006e004c63d8b9f025a31fc16f800b0dc20284645804d000a1e6c06f8c851caa03140ff81fd0b0a045408c80a3192e3234634863d03a610448358c98800b2e7c0508c8b006e02a40538009039e001401a81d106e23232005c001173e004c63d8421006e03140288f7300161e2c08a81a11bfa31f4641831f19b1002e036806b0016320c63e86e503f900060098c7b006e2e7c0928001173e017c10b8f7d01e9017e01b80c5173e01440098c7b1912069c0a0877f1f261e2c3708001015e034c645819719020b5440081991922161402f81d10e9632320cbc001006e02b48574141800232240098c7b006e02b4054800900da01bc0058c83191e07649358c8b01ea034c3708f73028242bc640414185aa07f207ac037015a2e7c10b820d1901034e01b8b9f0012065c05082df0281000664480011902034c07a8c8b001201b464181df00de323c01b80a924d503d60098c7b006e2e7c07a8125990a046e06f8e3081eb004c63d8037173e03d416f8e3081eb2e7c1fd80f50dd21e946838c9681eb08a45cf40d3802631ec0d38037018a2e7c028878b0dc2034c07a822f190903d601b80a9014e002464382e305da075c69540d3806e03d45cf400185a2004c63d8c89034e00dc06280af173e39540968c7f05be037c642821701a6322c2c58c8d07de046c000800b1fe23dda069c03d01420fec37d86e100163dcc0fe40a3806e03145cf805119220fbc3f1800103a100de01b8b9f002631ec0d4819b192a31fc2a48e54813b0dc41eb4037992202740928c8d00ba034c01b8c8104ca2e7c10b8c710012065c1018c830146322c01e83fb01421bec370806f00163dcc64781fd08fa0b4472082008147080c6418075013a0494646805d01a600dc6408265173e085c6388051032e0dc4051877f00de323c23e80c3050632641088585188e0f8414f4211806e32047e388dc8147049464680a307ae028c648809d024a32340698037190231c4242847d1932323c31d806f07b616145de4203992202740928c8d01a600dc6408265173e085c638805100da32b47e0877f0b0a1ee47c880a119160dc4051906b0c423262051cb9f01a600dc640821719223e440508c8b024a32341f084110145028601e83fb1a1d02765cf80131caa140c0928c8d216e322c6488b9f0142049464680d3006e320423483fb191e0274947411585a200240cb81151b55045e0048197022e3e2a092cc9101a600dc6408265173e085c63883ef08d634dc365411b80a21dfc37d87e31f26001408c81fc81f313fc0ae403784220a1c64c80d3192218ec237827f190601b41428c8904c202cc02d8c71173e00240cb81d7042a30846468c97006e325407c85850416049463d81a7023500de5cf8051001206ac717878b006e1e6c1014215973e107c06942119922016c0cb8c970042030c7dc8b9f192e101c069863d043a0a341088c8d0b420f4c325899c8423034c3e6862f1931034e64280d3192d080664482d51b5507461f78d0e828336b463f40d381a6161422f80d30042065c2c4858d1932323413e8ef481a7034c02c8c7b01722e7c0cb821081a72e7c0cb80d30436320413c821481a7080464c8021173e065c13580d3190216a413981d11fd6030c6418e9f04f601b47658c891f2605040098c7b034e0b546ca84dc82832e7c20084091916324c85b8d951f1a3252069c26b0402326401081971fc6034c646880719222e7c1fa802100123d540eb868b1a56322c0a0803d0f0a1ba468740d388ce00241ea8c9101a600dc790820904dd034e5cf8c91080e18dc0698d0f0c3a1ba2135c45f040232645cf819704e607447f58c831d3e3b2c7b986e10542323423c826a85432e7c6e48b9f00ca00f40098c8b1caa0dc420883d883a309cc5cf84671d3e09ac646848308fa324464a8c8f0c6e101c5378ded034a06ac0e88c7d1912320c18f8f4c84d70fd436542018042065c13e80c3032e32445cf8481191e) (ReplayFast.packedGroup 6 0x3e640f8889e8c8b235c42b8855147e3cec24c87e70fe21e9c3ba8823096a146c1c2885319420d9441a86d310bd0d360e08c071e8e218c43c8d53016e02e41a688eb1ab6191408c8ae69ab73cfc4364229a1d202dc05480591ab60734277810f0451356e874805909de08026aac10f20622cfa6a9cf0721d13536364864c9a8f14a48594d378a52154230dc5190c3532be270909098c315742d8857490d714a44354b558cde3ca465349cf846e331c193866d057e06fc12287469393127c39d41e58ce20c840f248d78cfa19fc42b4807900e235c5aa85cf15b5235e2e185b715a9201e4cf89c90b6a273a334c8d718e632bc76445ab8cda19a433785ab22ee201a46bcf6111ae318260cc3a509e61a7c35e86bf1b2d192632481fb183134ce29884ce978f199433384f3178d34be2fd8d848dbb0cec92e86dd188d347e6f88d77025a30fa688c6370c7a39c237bc52b0ded2b7e039906c93a7274c8d88ecd15a6175c4e349d39a222b7c84589d29a23364476685c9133d34160da8682845f14141174ca980d201bc654422f845e0c8c7a847278ba61c9a67eca2105262aaa679d1a3020533961498299143d338e33a8677164d2f7633e8bdc810311a421c848f1f5e020266cc299052e23c266ac611204133262778cbb8a52133a656cedb099911e602b84791f0d32ae3388ca7894e129401a485d90ba377a64dce970c76397a1bfc37f2459187664d861d193a110c6c94ca18c2e3c224bac9d312ea0a5c4c7449588de18ec24a4c998ab206cc2a84c978ac6307c3ac4c9589823c42649c11b09021d1a648c5ff1e3d323e3558a82991b182c2b882350bdd19163228c30991708dc8074c898ce63e7a643c075217512260358488801b11a406b800d1c2d2e8e0db831d1745306e60d89209903147c28d8932806f00dc74a4a478ade10c42fa4a41885e320251fca3f09c613ac5234a3f947e139c52046399da218e47354c85869e0b1c6bf4c83a3ce48fa640c5210a7e14320c6c18d20e2058a63fc06d04c61dfa5d3cba71fda49a263ec6c90a56194423080dd0b5931ee11b926498e3146c1c690f905e516b623085ad08b5280e5018aff0c062862501c6010bfe280a636c42d001131a633a85f90c35317619d8f3d2545316e18b8da125451fae2fc87ea98a30e840da401980324a72623c67b0b821a4a620c481086530ae5e1813119c9308e2fd85f9160130865558a33255a264260fc631077d000e0b680029837306c4974c1d96ca275c14c8aac862f0cec18b4c1b86762442609cd0524b63552161c66d058645724d3c9a70bf226aa5f9c27104da382a5f4c43b0882111c66a46cb8d96143a5eec67f14912f662978f94979b17f48ac48018bfe2002445c51511150f562dd83d4829308640a448d787da235a5e0c46f1ff9000e0d18002977b085c7cd4ba788e242825cfc4371a812e1630b8f3896fb09547a04b6d8a5e465a212c521084908e62b6823896d700e49534b678c1e43f257cc6c721951fee29187fa89bb061c26e44ff82fe13fa0dac6071fa905ce302817282c706d40b14abf805a39a2331c6770cc5201602b880494df0b0c8f9434181aa0d02509c5fd22cd27168e391c092770b0489a49138b9643b23b5c5ed0be6121485c447380921daa0dcc473086e2da48d587f881a714ac069855881f306e4076818501f123f6333907a87d706ac80c42038406306c1f983eb07ca314a101c20311fa0ffc1fb8c5a91fb3aec2028c4e8407080c75e48f38d92442a458d0d10d2d22be87082f2881f33fc1c4840e90e31a1c3e8907910c30a1c857485d8c7637ca413c4190e96105a410c67716f9206e278811f01d603dc83a48039cea1a4a400c51b1a21099633b82648b2b15742ca47df866e17f43ef47f3866a49223f5c3350fbd1f8e28e8101216a208a0bec38d093204040be420384063b1a3e6c5fd22a51ee647985bd12751e461d783b5008e3c3a3c2cb4f027e25a236ac6d518611e0e6f98d79025a31023c0c33700f6147c776824e8ecf149c0a991548ecb19d433b8abe8ec70e8484a475f89d62c623acc5f30bda0a0c319474fa58219423a6c04b10b90a169498213050a0c8a398c1191af91cbe6eb8d59025a3032395c34f1cb51c9e14c8e608e33128491147178aba0bca385c6091df11c1e07a866b250d1c160a383448dcb171c2e28ae28dc310846d24591893e10b42c884cc8da31b4447f832d11f91b46199832f12251b2e0ad816103721422327cc530872314230ecc9b1b05079e30e81e7134d154e06680390aa63f62310c37d07ad187e0568fa083cf079c30e8387133118766c681e68133036c04c461b8d5649b22eec33b151d16960c88043031d167e02480450325165e3ef865b0ae914ee15b922d2335140e1988c1318451406076815c89ff03b40d6815c89bb036c021809489b70b3c33486a089070df41ed446b83e2285222fc2970526275222ccc6d0d41108e25384a51df510863648d5c883f47a4338441d95f2180c50943df87be16c42dd899887bf266c2e389c487ab16d42e189c6806f00dc7bf83d50b9616fc5a943d59efe0f545ac414d8a8205321ecc609214d0f562b98f7f236505160a285cb22590f36019823f050622ba1e5c57101e90da62978d4686cb183c3648ee886af18140b991d31dfe41da1a3c5d320160a647db42f98c4e)) (q (ReplayFast.packedGroup 6 0x2b3c04c8acb158e138455e85090c0e14844718a8f0a7e026c2aa8c59128227e403d885f15c20a5c2b186070d522b3c47186ad0d6202943ac850f044e0c846fb824b14761dec3a24555802214840a991b9210210c42a585a5228914263548acf159614845638ae115ae14243048d3915c61384440450995ae1aa4567809915962b1c04d8ae111c62af41d7838d0a121b1c2aa81532102466419385e30cde46e22aacabd11c631644a089f900f643fc5b945098cb62b8c37288af03a1026657080990d522b3c29086a9159e224c21188e30d522b3c87a8509086200444498efa81331aa45678ad7013210b43048c67094a1e447974099958e026455e86530cb62b8c3728eb105e50dce0cb831f250d065e304842d01ea17c42b48da4822b319c95d866b10d9026e04d86a9159e224c47185210aaa065c24f84f11af6131c025870f022a0dcc7ff850f17460c7c3738a470d0e3692387c6071a71065e04d8ae123862b1c3548acf15961484363865b1a7242243038abd15ae065c3d587c505e617244d045558d522b3c290809b0d8e155427885508aab026c04ccac711c61aa456786c7108a25042908d392112181c3058abd15ae0ebc4fc838d00f62dcc04c85548137026c571858f89ce2b2a1a6c52710a1026e3548acf10f22b84471870f158e127c891834d1282163c4428ad70c0e158c63d909f07b227e404d8547157a01ec5bb488591022b8a2c7c8e3057206fc6d282890ad20d4c2c7923906a90d3693a810f06991c3e3548acf10f22b2c2908ae315c2194c38788810e8a2b5c30386c3151e152c44287e31281221647182b90d522b3c35686b102a607c40c8832913f201e4113876090f31aa4567852115c221e447188930d522b3c571888115ae499418f84230a1521e600888e30d522b3c29090f511260a2443c8ac7093e318c3fd912302ae0c7c21785db0bca214c0618013127646da43cc8e311261aa4567885115c62b8425588790d7a220456b856310da108c6a185088847004421148818d5e1ac47e448798d5e1ac436186071f922b5a428c01102a62144601810b16a921b6292842d01ea4a6c28648638b8245ca42fc5051b890dae354836b253211c47d54857958a468456a4855847a214e0088ca724de00d2428c2b902a64aec2cf8cc722a9211684c90810bc642f208ac01107664a1c0ac8114908319c40a3c011028d09be14c826e90770bcc870819683a7089c0e9483587be2672417c6050c99208e91b8194901f06b40bf81cc8eaf0e643ab4809863e057a3d9c011021647aa3c1c6c90c8d1c7610491ae8d2336bc08f464f8ad2182c2fa874121dd14d63278bae871f0d9c1c743b98ca6197434843b78bfe1a5205dc2171ac102e630585ee816f37148f640a98202337a02ec7c30e39016e271909080b30a6486d40258a421082011c5231a01005e8c18d16802320bc05d8011017202dc054805b002e009401182a7059a07dc41283b700b2073402e852d07721e0c29a888f0ba622341e2c6c920590ee602c805d105e008c0088879052614d441d4059815202e44178023054e016c05d82cd104a01645d68887024e210410c8fe080bb0ee40118025002e07dc02e854d0a9e10542c086c287730edc05480b9105e008c153805b004a02ec1668825002e07dc008887900b2223c8dd8293110e1e0c5d685d30a9e0ee444643b7804a005c011882f00b602a405c82a703ee02ec008887900b20c248eb83b709ea214444491bb22f222121dbc0110a6a2242013cf3309e2199c83a4023878a18448d683c510460d9430888770f6602e441780b7101e01740138023002e044c83f83b70022202408088808f6721e40e183c50c220174013801710ee46b41b287b3076f10540f883b6904733541e2c82f0176004405c80b70152017402d82af0c16208c44681f1059a231c412883511c217344208bad039a14b41e2841690830164093813317cd20d6008888d00ba13d420b48238c1607c443c882f0532016c05c80a9055e02ec05b8059059a209444388230f062eb42e981cd01e2232a411c0b9105e02a4157805b104a00443c185c90b6e173444688d5234e23823c1c059185e04a46b5472989f210ca370cbd102562eea36dc10f1a651b5630586c28d2b1aa4928457b8bf21aec32d857a8c8b138436d851d195d164e2ff855d1e390c5e19683168a6b017420b434d8a92421a114ce791ae502ee11488a7069a016405d8d750c8a008c114801719f6044c07f8d6f00b61cbc43c80b9016e14d436a835524aa236c2c9852d0dc21e0a29ac05b00b20ce417e833910c619fc19d869510da22fc25ac2b9233102ee43c8645004608a400b834d19f6044c07f80590a6a14b486680bb2156235c36a8695096a218c45f833b180621b225ac0590402137c46b8f3b0fce1e9c67d80ff004e008c24b84a9096612d428d83851e5e226205dc5350c8a008c1148017069a33ec08980ff1ade016402d872f01760bf447e907d24aa473c33c872918061a543c18593117519166a988ea869b354c475864505a202dc05481cd069a05fc0e0887901720d546e28d5b023222ca322c0b7015207341a6817f030e03fc0e082291aa621e402d80590c8a0bf483e82b724aa0ce433c91cf104613ac273889c90473cec3f387f10f4e1dd41af8eaf0d6e1ae441a8823198e211241ac8a31082) (ReplayFast.packedGroup 6 0x23de4d1851f11ed23d628d88f49b2302f405582aa8b7f0f142df4d758ba617045b045bf93a216e44ea43f18b7e1a3c1f8899d0b822b622dfc5d70ba216fc4e6485b8ac20eb469543c5933218348d689990c1a35d46c691cb10b60f142908d911b2617045a690cf165d364e4dc90cf1385364647d85c112cd11ce00d83ad247600842c1866b0cca11ca6bacd751b1b1b246a943a5874a06d210acfc50429361647d83351321360e10791e5226d35f63558a749af712f43384d799522097a6bad21323f135be08f83009623139c2758b109adb0ccc19a8906962713ac2738b12928b146c4a24c8393d60cbc53149db872a2242368c6d119060cc419b89da994f00cc00f81f695a3147c5724999994e244e48989cb0b822d5a489c5b30b9a2742129c91304a6244c56889989ab7258c50d807b1601354e30286270c8d246e19a891a9a87127c3384d2b90aa22ca680c3a7083133ee3258f4d23a5337e13a82691cc932be7ae84a8995b0d241a580c2994f2b543138ca690db007c4364caba0e63712653cad50c0a1e0a64dc2b705ce3f3408f4c7d8c1e31f2601c1111805321e345913f247212841b88dc690370afc40d8324990b4acc8664c83866a1b42640c7b303290b5619a82d490571b244154177866a070c0bb4c7ba55e1322631c6c920a613366f3855088e711cc266475f89ce1d7a16ac10105a92b5656a8c598b8a17344ea4b778d562dda60ac39308b51e0630187809807042401a4265893209925f1c51d0a2a25725e8c2bf064a41cc1834bbb841248e25d3c56911652e8e46b853a972303ac1814ad596b6174c4e54ab3866a33da51bc0ed022524de5598ad5126d14162828c81155d238e64d8e908dcb10c408d442986721cf20dfcb91078206fc51d805d15ae2b844a086e5151e17e419a8a37064e1fc4289851f0a3a14643ba8abd158e2b3c89181c30fea1b4c19c89f90852185c8cf44b5857207bc663814f0f2106fe51d867f17222b5c57086e5037e14c4570810f1d660e1447184cc837f19fc5638a370fda1f9c54783c105722e8c5678153096a35fc0df834c97471f042fc805d0a2a322419989f903de2e8c0488ba70c3214cc90c8790974f1b6486d828d19152e8e55e8b9d871a15f25c8c58f15c52e3e295855896ef0cbc88b458f8bba163c51d4acb821e238c83a458f94da163c15a82dd02322b2a5bac0910a6606425b9d29324290dae299836a8dcb2b5c3728ae0946f28dc3494a5b8c5e18c406145dd96e628ac5b985dd14b52dce536833b14752dbe8c5909c96ab013442a4ad18b822b4238dc71b09f92b7e42a84c89567146428f8ab295ab145c4984ac5899a2afe25184a103de291e0f48034947f499c45f499b815e02fc0e6493b8a62348c26484a310451b3627d8ba68a6b14d4366843708862eca411c8230325238e08788e291fb0aa473048eb836e451a471c66f231923867ae815c8023004465648df8022321a46dc01115bd23660088caa91af00446534473802211ca46ac0111905232e0088c848ed700443b542c380220b0a38cc0110e311d3e008874e918f004460a441f8022107a29dc0110a7505be008816e81c3004407048bf802234aa45dc01124d5027e008809e8853004421448b3802247fa2b3c0110acd22be0089270914f00448a748a380223d7a44fc011246522760088be29133004490f4893802247f2448c01123b9223e00891e8911b004482442c780220b1a444c01122892216008904491030044827487980223faa436c011157d1fde00887f68f6300443d8485f80223bea061c011018500d6008803490ab004476d485180223b7a422c33503860d8a40dd07306011e460a387468ef70c2c603470591b2248c19b89e48d63145428d8ab28bd70e3449845558f8e1eb402d45098c02237a282c51d0a3624c201dc03b0a19134e1c290a483cb13ac0f2436b812247340c9841b22750c9e33f8c88864302440c942538b9a16cc4cd41e59002435208ec60510ed020e008928702b2319c2168605063e1c142f88b9d01060a7208bc2372262046a02ec6a9159e148402e409b8bd60ca202ec42100b9026630291ac80bb004447186a9159e026c04c849f0a46017408b889304a60474218850522890476008849f0a46158c08b81e5014a32c4287823d047604742438159006a18cc2ce839d0705079600881531ffe10c48a2417b858a08f41914117875a447a02ec6a9159e026424f809b1126238c56b817b085a319c9438fff027a056462c8941022e01e402e81e5028e010c17641178022045c1d5904c82f7004455e86a9159e0264291849f0136224c47182530a822b2c1908c59128227e403d817b09e235ec40d912b098e143c5bf9041009605645bb8b6f006a134c1b88b7482f72af447186a9159e026c04c82530642250462c89f900f62b5c8b1805d95c21b943548acf0132148c24f86af0d5a196c358888509be348c26380ff070a05ec02e85748643127c0a98fff0aaa178c19342538d522b3c04c85230136224c47190f50e2a448c42a41e5a50e10b47e783d90476079424386870c6502660088ae10d522b3c47180990a8214fc28486070ac62a3c190842d1f9e0f6408d8759190e27e42c28f0f1e5e0a5c043825307362e441eb836b171d0c8628486070d522b3c29083211a722b8a190c5090d522b3c44984230d52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36245f3443d9c9a1d62202c43d17be34a21fbcc55080a0ffc1fb8c72880b315c2028ec28577406c15d8d5496ab3a2c1d7801916fe043c5aa84c898ab315463783f907f631d2637cc6f08023b3a745c5310a660eba740d25b17cd2dce313817316e6474a5eccbd90765366e08c89c09b13366c1fd8d8885fb41cc17e4e7f98ee474a73ace75181938fe4478e3e9cfb2edc61989a09c6b389c0988d588b1339f471a45878b0e16242c68e8a8b0f38842c38e2c9cf331dc72b4e759c420fbc7124e71802617ba655cf79195539ae141823e9cd3395c78080130ade3c8272bc5ef0be201dc0a34c559d8a3b042038c548097012c42d4d0d80960ed200bcd0d042e005a686cd0d0252357a72ac2550651392610d8dd7025a3562720d1930769044e018801f022531c61e082b911b119a61be8f210c410bc61788668979319ac3338bc8986731c4720840707f230ca720cc3f07f63a0a15dc4c507320aea31cc6391da639bc31d8ece9af735ec61f8e9307de3a222b5c66d0ad615b471fcc03059d38d671a8e80881f12342074e39859e012478543038b360c0a71acc3b07d23a1a638ce931872100473f4b1d8b6215746384953963a14644a94e3192aa14645904905920a147c4fd43518a521b2493e841319320d425f1c7b10b492c6e497851d1539253e5f18b1b0a32253a45ccf37101a146445c48c79c06231c4594e2f948614744884e17866a2442487d28f08b52026404890e8b2f1a4c3f387e90f82165a708c07500e23fca1b5c36d05a603fc1b548cb913e232c01a4e0f86763c9a706c2c5046634d61948ba90a01338e1cd885e99933324654c1e910b10aee15d82ce8c2b148430a4c9f8da625da390ca5f0e413256299809103de486485280a303d22272630c063187d23ae1ce888e9197053c47588ca98b73d5c949871494bb085c72d49e7a14a227405143b9820214741dc8cf693bb0cb419989dc865f279c1978a5c921b048c6f592852521202619a832d12190aee33782ba837f1a3c0df44b5878212d2403c32d18b50d3664f834c84a7094c403449581b2125236ec67b0db90b8632982e0838f035c0e34719a0361c6238ec56d0e3906de0db880896db17e4630456586ea32521cdc56507352cb60358ca8962719cc6714a6189422db22cbc6750b2d140e355850281c3149407042e18d5a0b822a9c4390aa51646292859094bf035469a405f833e017a007c271001d001e0d28006944b1b24963492996262cb20e3c19f038d229e8a188a687c73a0c74483e31d250af694282bd0241246e494891b14c1277e4ef89e9065e297a4efc333065a277a487ca250662243a530c92914c124967068925066e279a706c333066a240a703c47b125e0cdc4f84917922e297419889249c0b0cb453a4917866a0cb448b4dfd8c2221da6f9c963066a2a926f6c3931e11379e7558c4d07d23a926f1c7b1031d377e42c901e9bb728f428f89109bab24bc28f8a969b93066c6aa4011859a0042688c1291b392c3e594851d12c529ee166912f0af9298e39d8d7e929b248428c8a7885db253428c8b0e85770aec60182ed111d21661d383951806215442c49e1898e133c2508c028c73344431c487990f20c8a4c2c9850b9a29ea1b5c38506d52476531891d066e2782531c32f0662241a495c92b123a0cd4531492b865a0cc449542d58ce60b549404b3f8ad60f441c984a525511c660878719167d371e0a98d7e962b13bc56542b184ae0ac257acb0b0a362cca428c03306f621424aec95d0a3e2bd24a8cb0b0a3e25a24a2c4e709d62c52322c3850c8923164a888c51289251e4a38dc6948b19f433f8a449b8f2ba428f89529b830ae43fb4d9f836e09126cac71517520d52676c68f061521fe0a5823b0185055e0ab887f0a1a19bc90d487f82ae143a3fbc7f704a22ea2427d21b1afd059e427858d19da059c43f8d9e990744545728517163526ee4dd8c8295a336545684d6d910a4252568cad1129d25464628950990f35b4643892a9b6328f428d8a429b5f2a5c19d8a709b5b2c0428d8b289b571ecc44782ce9b4b480490589f09b43365c4aa851b1295365e28e851f15d9249e493851d0a3624926cac51d0a36250a23dc33508f5364e076877a88f70ccc48543eb88f60faa627c2cf1eba30425e4d15710a123de1c68a9691eb23dc28e88f495272a4c28f892a978b185c7c747858f0a2a02178c2f1178a2f246274d7ba3de30e41fa8e849aeb03b46bf495d92ba145c4a14c87866e27aa57ac51915e92cde1858892928f147428d89468d9714843654af789ee07524ddc32d066627824d8c8c70b4d26962b080212476160c89f820907e1268e2bf8d7a9333266c081439b87364b3242dc0ef022516fe0228049032911ce2b0907906e244fa1f8c39d10b50f161e289990b7e11cc1d283f08fdf13bc20c44738b7e14a44cc80210ac2181c0da87ef247611cc25e88b28fdf15840108607036a494c91d8c870412216a2dfc3c50fde35d42df87ef9332181c57b85d3137226644d881f503da2bdc2e989a321be1a2c15b80210ac223642c18385134a1eb43f790ad1381269616989bb134a146c02d4af793320f144d881f503da15842c1868b21be0adc01088d9070a2ccc1e291bf166e13ac5c082d30962146c57b49b1878a26c42e885d3134126c64ea85d715c1268e27584e71361) (ReplayFast.packedGroup 6 0x1f043cc87ed0faa1a4c33f914b237a376c2b48d2e984317fc6d08de719b20e342be87c50fda1a4c610867f1c2d33664aa83351539254640485ff1c0e379c28f89511bb6375433f8cd91d95202636486051bc6319430a88770a2617fc6f3880901ca3b4c34948098cfe452c17c88089da71f9c2ad87c102ba15f41c689189bc7181443b8da11c0e378a1a8c4ef06a1057615c8237198e3b1c5d4803102b93b461c6924c9307174c4c14e9f8ce61db43b78e9f0f793b3603d90429d9717fc321843f1d65378e2ff8de69b8317fc1c6859692430cd41968920922727546c689128b2f19cc2cb86550ca63fd264bc749049d2416482851b0a3a240a2cac5b70b2931be80b8c6e983306ec64b42c38c0e0b0a592c56f16491d5e2508756978f2f1c60c49a5a4a626922bdc7c90af5369e2968de284cb138c132471b8a321c6a1f5c27507d5345606b8da699370f046e04c9799363da2429c27b1a29193e75b885286e7193c1df408381060dcc08a42c38182325a160c2c105853b262ff85f916153b1e08d8c9308653b0e5a789690c362a02760c67f1485379e1708de69d7b0e341c48ac69d7708f43fa4351a1460d42249c26909253ade03980770a19061615c81849d6b13ac2844eb1a346414a753cea71409020606680808ff714fc21787fa9a5f34bc8bd861924bd3abe0608f4e9d5713bc2ac4ea98a62006c0868822840f081c7384ea78c0617ec51043a987520e5c44f4ea5969e0b4c5994ea183f62cba243c6ab130d00ee21683d90a4a046c3ac8487017e00ea74fc65321613a7621683d91a3616b2740c27b055d39e6364881885ab13ac16a4de79bce3222732c62723a605cc9498e599dfe16a272bc8fb0a32270a70cd265196208fc0608e4c96b3086c70c49a7874e208c0228b5892eb269c4ba4ce5814e02cc15790249607405c42f4acb8c1a4082554c6e717a9269e6728aa919ca269a470d28f11c124b62fe892c91c337a42f847f585720ca45d488e0874f167c8aa41258a4e05440924395a036043c56283a7072a291a158c04505611d4e3de875325450aee18582bb159519363fa864d138d27be58185ff16a5269e14a89ee8c9b17ec4d342a38c220a8c3264d818bfe2ba22c9c38d0b2535b60f781e91c7d1fd62ff89a68acf159c6b6416b86760c5c3fa835d02d6336265ac07b1969201e09f880694cb3d7473c492d852a200a054c1fb023202a248fc8231b02457a198c91f125a0cc45324e31846e34d2281c5190a052bae8e4882690af2bac42b4e09835a057a1c1c3830069352e26e8558923f0cd4196891e80470e9c0114cf98bde17c42b7843297f7180c2fe8b08910f221c67c8bfb0252352a6fdc39d180530a63738c2885fb0bf4192438391ae0e0a6aacc0b1aa90f360a383cd006937d630089029bcf195414d495f890e1d6229ace310a3a14d24a9c9530a3a14544af4707862e1c1c18a4d81808e2d6216ec2b506760b724f6c9ed0bfa180455149ed93da17e44f54d4f94ce0cc44974707844e04f43834bff97fe04a46a74d559602180c50d4d518d522d42690c1011285242670489ef1c1224225a1c39f24e5213e53382b514650bce1c690e305e50d360a9884f06991d0634987e70e82322258bcdeb1afe06ec1924741a22e17e451040f9a43603e46bf439381220e4c650461d8ad238f43a085a68a6b14544b04405880a14d4094861c95e32bc428d8b1688c3182429980ab010e3cd4230842d21c925164a28b42822713140894c4d9aa23c942f64c45989a3a941fd8eb6979f349c6c081271bf5287e60d85191542253419d8a4a9433348462181331be9255e04780349273355450f85f9143110262048e81179d17ae6268dfb0266349a2eccf5b0c8d1006301894287cf0f9c6f343ff926617ac49c43e787ce310c1fa8e9c87cf10041f38c448227044c68641118222377a1f4c5710bb10f961ff83e507d123ae28a851d12ad0ffe74e8c4307e63a8a1d6c3ad11d50f961ff83e51889307e2b48c1f1e5a17ca2ecc1470bb201d472b4e3391ae142a700c401080e3a825acc823012e02ac7a84b398726182459c4b4996a2145459a4b2782a6149c25284310a1d2bfe06090ea956b380457f8b5893bb15bc1e6c3cd164917660a385e70bb202cc5a4432f93ba0cba504c55d0af127d659985fd1419242619a89088a1328242ff860113f50f3e2848ab50c0627d21c1c43107050de61bc83cf0eb12bfe2fc85ff16112bae5758aff164d2826504860315c91b2e01886ca95ff0e1c1c58afe95d70e241c58aea82933ae47328e331d6a05247544e09866e0ccc4964e018bf617e457f4ddf90aa377a447c2b9111e0f34700429b8cea0a6a1f4cc4b07d23aa2700c66d164a223a6e9c23f1ce11b2e21886ca9b1312142fac47d0be90f4e06183d3082d2d262b78e571e4218ca592c42b1f9d2c16592836d1691259658281ff12c92bf63558a7c942f285c2fe85fb0bf227fa50bcd89142e180c57e4d898bfe18045004d558bfa18045ac4d3f83d207bc6d54d299e4a0752688c61720190c0e15b885b1c720c0a0c2c325030a3572675cd3f1a2231d266dc7b9127931566a8906b0be1314e19b807b23f5304e70483ef1c0110266098133025a33aa1fec1d517360fde1fb8c5508120ff42018c5298df158c303876a800739bc6e98e591d7234fc0018cda97bf)) (q (ReplayFast.packedGroup 6 0x1b84101c61f135105f67ae8ca702420f6c101817d0dc1132e0e0805d0a0a05243818a8882fb266c30f863302fa10f62958cd082fb070415491c30c722b4c55c893d15922b0c0be89f6875b132c26786670d7e1a7a153c30b087a06d4153869b075a07d416483651b710a9e185843d0d8a1a7c33281f10d4e23343068c63054e194221ec43d0616181c078443d836a10f4185869d0d360eb40fa82c912e636e21d6c3ad134510f60da830b059a009c30385630d8e25cc40c88d3087a1ab44cc43e5869e0f9460d8a7f17422b9c1e1810109d234c24b9c6131dd11b865e58a8917d624d40e186e0917324f456c8a3914d6201c56648a1910e10244128bad043a08640938bd28d63017455789f3150a2ae433b86b10de502a62028a35132624c45578ab701522ac223bce2108ee38a2406c80d0a3a22e4450495f878a25d24a6c94d05263d0a4a6c973052e271a1c1c28924c90de61bc838291bf26b430188de84231a2415b8f4703da08422fac6890be907ce7e29205064507ae0f581f3006916b629584ef1a8e32642d68542925f14a475549258c26158c74e4913808a44321ecc56307b124463548b4a91f3075c10a48df91be23e2471c1d71b05237e4df8265136d1b962b786e51c61213e345884e912318140b786468e231a2438847d98d56278a2fac2b70bea3d1c0f482108beb0adc7ae92070fb23ee418080bd023d0846108920505ff2e44903421186020bfc10883428b5f15a452d80c30bea16ba2d6c609015e109c2d6408d874602348264023821a008a340c6750a36164a1d5c75711220eac08684ce8cc712643408662915f2c341c68b34911f3af48c447bf8cea1efa427d10701d6481a420ca5b1c790e660f483991c7d1e8e0458ea88e230adc01480b10efa35ba30dc08f074632822cec10513cd118e94185f30c5e48221ccc52f164a0e64215825508c510962959243084a030a15ec9db115d0aee2fc89ee84732dcc129400980121824114d1ad00750026004803b0d1e0aea06ac533011a4322004c75f0011003e299808d218d002601d868f00123394007830b04522ce469f400f80760024304848b0c35002601d868f05761a3c18582a9007615cc817800f04520f8406a81c9039600245af8e9480133a4472f84350b0a15a452d80091c7a3a5c47184271102337c23787a31781035600782a9007615cc06a8102845346c474a40d58d1e0c2c30485331eba16fc5328fdf200a430c11491db1465003e304803b001e153c77c400f8d1e0c2c01d8573001e06fc4278d7b18660234388400fa05e1a3c18582a90c1200ec299857316723be42a38f5d0b7e07dc53282bd028e223c63b900501ea12a4420868d0b3a161411c8d95069e2b547308df11d2635dc74c8e2b1d1239ec06a846d09b2003a427c6090a663c3c23283bd085634323a0c6091e1e17b47e7808711bd1ab64af85ec8c9f127c53d46238a4e4314327461b812214cc6e88191020a042c03982cd1a7e00cc4f345918c12109c5f2437987a20de22bac85510810c9e21691b88537249444f416b8cd6188a08ac601053500ee2b98c2115aa1a3c19385730076045415c87cb14121a3c2b489ab01e9045608a8595184219d4912816b0aea19fc34987e70fe21d6c3ba85910bf2244c3de459195021e1418b45758b2a308452b8911149617e428c8de682d73084519867f0c35045601d856918420c9c1ec80f50c32089c5ee86930fce1fb43ad86d902d615d43838987022a2a022bac75b0b2a2aac4978a67109e31a418c8b1b027a4ad20b5ca57146625fc08ac5f922b500ee3478c2122960c9c01d82b9022a353c193868f1842452c01d81150ae6282208ac52b0d261f9c3e08609022a3a7470386ad0ab6342c2ba403b864e14ac610914b0d261fc43ba87e50ea21f9c3e0859502d6164401d92250c361d042fc8c891227395c50f8f268e8327545b092a31501186e5558991125e2a842fc85191f3900ee3048913007516463e0867514ae29544888a290bf2368c634861b070a38bc2c88a4a82d71654610914b0d261fc43ba87e70eb61f04193867519b21ab46ea8ddb244a3b0c3a0816b1299376e3048e9d0ab63bca6eaca5513b242744bf482b8c4e20aa67dc62705f233ea6cbc30b1ad9353e718918c99b32a9c4c8909d13e130861b2832694131fd44d5c30b259126a611b8d9492a31b248444925847a229a356c6ad0d6a1d02490c39f06a1065e04783a32099020e216811b022e19ac0414115846e1cf40cb81149227156c79787fb870a15e23eac38514110c9e2b983268f9708dc6f786311b2916564908d4e866f2a9c19a8966864f1f5419385c50b6617344d58d8d13510c9e193833719ca1f5430581ef03d20b8454b8a3d129626bc5858ec90cfe0cd414c8f9d068e3e644018da103f22c1c30c8ddf242a0efa19bc3270faa182c3648a3d135e19fc34987ed0e6a1f2c6a98b070b2a446c76a432785c21f544928327142e379c2898a3d129626bc58583370cfe14648058afb0fce1f042be8385194e1fec24f901f14f60f5c1f181be864f1f5449282e1181628f44a583271b2e14647cc8afb160e448c73f48098a26108219bca3d129626bc5858da1140a19fc19b8f9c8b2b28f45838595135d1f563ea85c50b9a244a3eac9510c1607bc4048ce503d217fc6108ddf037e0e242be87c70f8a) (ReplayFast.packedGroup 6 0x13a61f08fb103de0ff2266c6c90999132e69483f6897713d45758af888d312f41da435388d20d4a0ccd247033111a623483f507da3012234cdff080e3002232c5fd22d10a1e2b08687227e42bc060828707ae1f4222cc3090151111615b868b0ac20c2435081ed03ea37dc35e88d90b0615948b044378ba624b220ec94d1546263414a89ea87cb0f14571435398263022171c60d0d92191c24085e5212a39e472642df9cce0b7c10e821b1c290b7e6138219181d078e14381e306a60b8c2d5423f8d7a0b7a0b3c5311a46467469984a3123d03de3648d5d0d821b2421b809907ca43fc0ec8075047e40843c18d531366179c2f4844509be15342a28459082a0e140268c770ace0e5c14682b90a26089c906841d1e2203ec07b8a6308d211946a884bb0d66180c4b2894902ce102220ec2b90a2601d411386710d1a132c44488d51832347c1e28a231212354446f84bb1c92107461b8c3d09f62fba265c68d21ba140423484cb0c06119458644cb8d1a119425dcb1f121209243a287a909622cd2234ca2308cb0f142044459882237a400f8d04888b18a43648d53104d10de6b886c109ea40847588cdc87ff0f146f3435786ae1a2c73243e58c1e0f9463b83a3008a117423285e90d7e191a1f3c6f916510f962b18762864f167c63b423f83b208fc7a6862b105d0b0e663866d0235055e293842d064e4aec0ab866b0e81029605282c31e590ab61d085630ec6437c3098759014a02bc2c8845d008a0ab21efc67722110f5633a86030f821d0c3de9093088a093a1d6c2270f9907f627781fc875719d414b8c970af50e061b491ab16d108560658c7e840f3f14103821486d311a421b87f884bb09741d34259817a0962157c2af05320a544f442af94160a4c54d42a7901e48ba12cc0ab055d080e12c82a882bf31147008c4907f2310a054c30b0152080c34e856905921a1c22c815f179242bc060862084070c2c05486871e6106f65df855082bf19c4428913e81f3148407c810309fe48ba0adc0c11fb902a60548511015202c401481210042029c0e68149859a1022054c0a902920c2c30280f081530b24185814902b606f434d80a90d8a357436286c109763ef432384590bce3652054c2c9061606f434d848302920a9c1b283af05e20a9c0a481bd06161a6c0ad8cab059a0b241b28203075e0d9429b815f0151080e5be8a91015a36520afc15f018202bc2408d9519ba192a0dec30b02921b1415381bd06d2080c1668cbb037b056c65582cd0dc2056c16481491336187c91788db01be408a0afc36507020094219415b859a0b240a482a70616057c34d815b009a1b9c73183690765056e278848307aa0d9429b86c50bba0d3c1d5815b1eba319430881bd0ca23e941d68ca501f611642f28deb01510eb61ff8a1882b70eac1a783650bba14dc09083ad21fe268450c88a107fe48340ad8ca4875b04841b2853703d207bc30880350ca20e047d280a8875715346ae415f8616052436282a702be05841b48203a32a14a4632416186ca0eba0afc2cd19760b3418581490d8a0a9c1b283ab0bba0d3c0af8f5d0c2a05846f58123015606bc54883df194a24d20b0c69f247a3824370415f82920b341d58365054e057c87f81210bba0d3c370820322fa0f7a0afc12102920d941668537054e0eb430a85dd02be05841a78203002e3e941efcea319a60ffa1eac34f07ce29fc5d08ae717f20f0c1c585b51d7d0eb60a4861106161b14153817d075e176417843ab87ca37644cc83dc85174764101cc2b026e04ac5ed41e795ae3af455e415f932a25e44cb81e70232138c6c34149854e0c2c0a4815f236a01341458e4103ee0f54101428b859201340f4828b0d3a1a6c4098a3e85173a2c5aa83ab10261a64731420393420b34026853706160aa47ae8e4103ee048400b81dd0405057e18582c9075a05240af92970615057e1538149059a0b2429b830b05523d740af812107be005c34d853705523d7436380f10a5a009c0e484cb069e334429683a7134e060455e84050bc610bc2ed828b0f61132e6538f5d1afe371c0c084a90ce218242f085df0e2a101419c86b087bf0aa41ef4017904a132c00b812b026e2f5c10c8bd2802f005c60b84cf843230b2265cceb025604dc5f343ad87ee1a6c1d643df92da26744bc8989132e0f7c14b917e87ab07740ea82038d3a1a6c25e845882fb1b1c7754113822607520a4c149054e0c2c0be83af009a44441648e410dce1a64775417d86160b34013415f8a6e0aa47ae8121099d0526153830b02921a6c0be82c909060bc416482cd06161a6c34e815f195637ac09081231ef2177400d8f5d015606bc7758095194a25020afc4830a6e0f547758203069e13a42678fa504b2132c40c815f015202fc1c0843289d3153436a42038a6e080c267825104f70c8c13d8d9487ab14dc1548f5d099e244c1ea85dd069e45f44d08ba51cce209466d816d0202155c56044cf914220d420443d58a6e153430f89131a72365430485e30151096e12d85d507aa173c5a944cb8bba329449e87b9179d0eb624182f084b70f541ef89cc82fb0c2c2788149854e0c2c16686c706160b241fb83ad02fa3bac29b84cf02921b845df81028293239c2ee834f0eca266c30f83dd0c663c140a484cb151217dc326881911724074615812b026e096c5f044cf962e))) (q (q (ReplayFast.packedGroup 6 0x11c6eb8f151a1232dc8398da902da00e40d7811f0052015c01f8123001a38ac1e280811c4602842c385a91e0e2d8a040c4390aa602042de8086814f011c6eb8f151a1232dc8398da902da06bc08f80e30082387c0558411014e389a055c22d053e38a40038e22814f04dc60640a184fa12047d640399c260324715800d181a384c65b80471bae00e4203853915c21ba432587a501421524714846d1a0d02860108e35035e05ba01cc3e11c26010470f8cb7008e375c6068a990072343c05086e90a9210443d284771a0d028660680471bae389c71a81371e2a3422043c0cd177201fa040c03920ad010602083fb1819010665b8443070a011c6eb80810082214c0434041808e375c02b8c0d0886010412080e70dea1e943fc4041808e375c4298e1d00ae30340288443019a01a400680a702ca010437586f50eee1e9424886350556364413082770f1602840d381a31c522e7c6ac8da91c4603cc1178dea814f011c8818dd6810f3874039807500ee450c6d48e0b08ba0c4c4344081981a384c65b80db08861bbc3c7879f0fb62f041218e2d1c1617a46a08e2280af11bc2368e2d114638a2023cc0d038204cc3978d0901d6011c71480570102048408f9073109e02fc6d4874b251e387c71184fb03723892040c057038204e471380471c5204cc684872f1c4211dc0408087014e38e425584c51c3e40fc01e81bb1c3a36a4035819f01d6033c0288dc501563e949068f4d196e09045f981690e4902ae1b3803d00d6067c06780511706384c1338a5f0efe1bec3bc8f8515320e3c1c883c7079217fc26a84d702421efc16883110681029e0dd80bd08ee38a40cf80cf00a2059470e8da900d6070429681911f4e384c1ad8720810f07040434081838241cc39740578266015a03ec03900a201a43898f751f221bc437e8b6b051e01f2032c443231e010202bc2cb1a110036606800d1c4e38d409b8d0901560d0a006c00d00ae15246eb40578382011e6eb830f181900367128e2908da0fe40328e21001a32dc0538dd701be30347098039008e388c21c864d01020a3c82b4047981a037c70980471c4a11b41fc80c500ae123c3ce86ed0c721f6a02bc0df1c26303403480571c4a11b41fc80c50156110c2f48e1f1c16098c06e8f891f963efc83081a51ab236a4079811e81bb090c13180570456073c45d80db042a06940d48da901e6356206dcf910a71032631e8e2a814f30340e08358808f38b40238e130c663032043c72f0266184a023c06900ae389423683f9018a09a424a879b0f1612240d48646801b019471080571c520fe471280dd01b6384c6eb80c91c4601bc0068e2d04d218ec68a400d9c46036c6eb80dd1c26303402b8e251c5211b41fc80c5014e387c0238435010e115c247800d0f3a099c131878d1c3a382c920929b1b51029e1b4879d0f1a2e7a023ce2300de036c6eb819f01ba384c60680571c4a0fe40238e0b04c61ffc2018d14808f011c06e8e1307f23894053825503b2410463b80991c562edc31e899d072e36aa201c5850c6a346a064c0dd1c26389423683f90d32036c02b8e2508da03143cd84d101ba100a032ce2900ca032460644038806384a064c0c91c46100c709863381be375c1acc35902663422201c26904c618cc716435981561a32064ce2508da02ac201879f0f3a3e4437683591c26037406f8cb71bae10e40648d090d1b0d0c397435987f2099c70e8359196e303429ccbbd16d50d6606d8c0d1bae04cc39783591a11100e1fc8e25018a123c21c8cb701ba1a6470940659c4a38a42368065196e037406d8e13080630340288e2508da03143cd84d189121cbc8398da888070fe434c8e2480cb3894714846d07f20314057806900ca356402981a90f161c043cd87bb091e10d422184391c3e388c77f84f90a7213442c58e2680cb3894714846d07f2031405780ad014e100c6eb8dcb181a384c01c868d00ca1ba43d286999a0e38aa346cc0d177a384a326cc0d0072014470980691c4a11b41fc80c5015a10e4040848f0482090c3cd8e0b091202847968da9063e3872201c0691c4a38a4236840300be0144606440387f2389406280af0f36123c2218e1f0b16389c09c8c0c87f338941fc8e27080638aa1fcce25015e39d471583f90b16387a323cda920e6356231cc2430c6717a4705430f8e5e04cc1878d088c270d0c68445e1852e177e19d86df0e0d177621680a48bb70a545b745d9a07a42722d5c3cd03b20f2a2b2c153046e15920a8c151094e4a1a051c42d0145163e46b88b28af717f4379916f1ddd15964e790bc8aaf14c40878ac48a8b0ae40a78e55243114465c68c5e89d3056467144b593521cfc14484b489971b1c26684cb0d8e1a8c2888550899b1a1c34f43fd8d9215441fe84e9099a1ce43518511951e14b44a085210a22268451d8acf15ba201c5364511857203e405482ce899b13a41fe84cd15c513a636485510d8213a432843fd8d9234dc479851107c21b2469b88f303ea0ff2288c3e1075e0fda266c6c90aa21b0426686508a0b0ae46ca44cd899a1b2469b84e9238d09ee15c827a89d3414c47986c91a6e1442266c6c90aa214b447985131a6e040c266905309d21414288cfb103e210645ea8371082d141613e8fb103e20ebc4cd8cdd00ba236c64d858f23aa239c1e291e321ae3b14767844114d1) (ReplayFast.packedGroup 6 0xcb418a92591c1e1f4a0e8c67d03a213845c0437f857212d20b6c10f02da059a144c2891ca1036606c8fb286eb01d403b80b3016a3f921b5c0330c1615c411a82138bde31042f94073804201c403a807304fe40ec41c41e1842603040f043698b6e1cca1b3c175203632a21adcb190a362bca176c8eb05d90d666b4812918590d0618491a501510c465c48efc861f2684570829522d50c0e076817f18210c0615b8f4710da35b217ec4f308b10bee19a8f1910890bde196908e85eb440422c4175a036155a06cc3330c021d0c0ba8cf0819714f406c80cb1769000e039807500e21df490b800285e719d472242d58a5221644f042cb85c632c2155c5ff1da10a8e1e28692851f16dc14985d8850f0cb43a9427d935e147c47d8277821e009a0cdc19b0db5020618485f480af44a402b808084d3469c25d426786ea11a212dc3e104b5098e2988394842b0ccc10a4261894a1b2a12fc3fd144909761688008848715b45dd423f8a2a12da005c62f001508e633a8592845f13ac1dc422d85120a8a115c68b134908562fe876083d7171c20741e78a360bca0e7c56907d1073619a82d483770c248d380a8837308e44e941af83e22b5a040c60d035e44a4143839d010106de36489a90c560a8a0d9c5fb0db21e5c3e28cff0712156c69741b18c4e2d9a0d7c39b050d06b63628d5283531a4c3f387ed0e861b643e781d3179906861cb904a827303042194093873e407c2778139047e127c0498f9719e5067e2168609183e149421184e90a1d052667e89d481c3102417385ea81a32f7c0948d3d07f634b2063cd6b185e04a468c407d80fa0ae41e080c703d207bc11b8cc71a3a03b43728034818f01f41e080c7059a012421181ed01c205246fd80d0829306d406340e187822c9c44940d1a49e28dc94340c7818e01f406f89d3059a01240fb92c9207634741e590fe818f25dc03e80df078203441668423176e181c2b182b9018d034606f82cd230a2eda063cc5b1bee23e203ec2cd0572012403e80c7162e034451b922f0291034607081d900920f049648dfb1a09031e0d480e103b201241e080c7035a38fc068839d259103460248d0501c1031e03e80e103b2012406f82b9078207cc2c2868b10da0c0460181b70606216c2b0859913a62df47318e9b1cc230fc6678d771d063a241f18dbf04d203440348367034211e203ec0e103b2012406f82b907820c340b2810f020a36ac0cf81a9029213fc0c38325035a07cc17b837f117e0df44e284f71d1e16247438dbd199a397c61d8d7308e2068472580c700f906b606f82b9220e271427b8e5f006e3a540f8895e835306a415c8c1905f906a617a82fb1035067e08782b924620ae458b8149938a13dc8a640e185722ea41948d3509fe043c27b83430401037e15c82a904b2037c603825704a207c4194827b13a603840a4850124ee0ebc7418c3303cd05266038049078207a407680350572054c37240e1980e0ae419480ed03d201244f38c1101c234d206fc2a902b6096415c83c10616067c06f800506460b9c0f889d3029106961e0808283470e6c0f5419f995a21e20c5c53701e506262ad8578819b1a2415b8eac80cb0334032416f80f6147c2fd85c7091a0e247b7844d0cb61e543e18cfe82db13cc58a41699cd63862074c6c9087a2b2c17185630c1a484480b86c902e617cc65886290b063d344d982b104a20264026874b02d2030c06f8d5d0572148429480f70a86332c7958db9190a37146bf8d67230e0ba468f8d7b078a2d8c4cf8e4901d105a630685630be609449088f6a8287297461840e997fa2fbc5d58c3502d203a209cc4ef1b1616b2088ccc903d20442090c5070e7503ce0fd800681d325641e1893e81cf1a2435240e39e4e272a06dc3390e7a2fe2064c5f90bfa286c2fd85f9160217e459480c901c61ad431a80dd0fce1e9c3da80db0bf2028c5a540db89360daa064c5f90c6a032406d80e301ba1f9c3d3896311162d2a071c5f91621036e2fc8b28819317e459486350d6a13ac06480dd0fce1e9c259865701b5037656a8696819317e406440db89d63cec3f387a70bf21ad47978385097203260808962818b337413d40ab8116097a053c52b1a7102865ec9110810f14dc0034081a09621c40268b9a80af1044438404784a209ea020c8b3028500fe4dc8ea1148500e660b84cf18e9003629b82de800f38940068039008e375c0e680471bae06bc6ac8007181a38d4094854f1a1213747758f968073001c0238dd7030e342460681371c4e062c006854f0d8600e43718e1e8073001c0238dd7030236a40c38d09181a04dc71385491c52153c01c8e2309f60e0201cc0471bae001c0c586c3030e060422a825c800f010470f803f000e02fc6068e350b1632dc0238dd7000e06b46d481b31c52388473a803f1ab213640438e230362387401c80b100ae014c06680691c56020470e8da90bd22014705408788721b32003c03f000e38d460640819c5a161c31b83ea800f00e401f8d5900a632dc06680471bae003460681291a12214c70e81cd101e05940c485490a9e36a43618e2901d211b40038f6d1c46178c705403f8072303404380a71cea38840238dd71e2a342465b90731b5205b40d7811f0052015c01f8123001a38ac1e280811c46028471685870b5218dc56d8dc315b1021e1f080a71c42)) (q (ReplayFast.packedGroup 6 0x483c50a412b8256061c0cfc1f1142a06b4084418787c211644e1806316962a840538b2102de13c461d412b9386018c4e18b4d0256061c0408a4b03f62d2c5a785f906d1061e362819f13862d342e18186833f2d340958b4b0aba06c40cf8a14836305bc3088617169e07ac57d419f969a04ac5a589c30b8605bc84e87c70f12067c5a7860f15f60e2420683c31675067e84e87c90e6e4642095c19f03e204aa0cfc9c300c62d342e186c50c1a061e0c382d10c91061e8c38a4a8303181c361416f89ca2cea053c0a7025f2d440b78afb03a22cea053c9c3014e12ac2b9812f159e0e2c2e7818112c22b3c36280631e260ebc62b412f825e0e1427a8418825f029c59d812f09ea1ce45a6855d0b6e15542bc4181814e270c1c585cf0302061c3d587c50afa15e42ff855d15f606c45a6418789be0e2c93d41818b9e1b1439c86a3169a292c2ae81fb0af21f2439b8063044105be1b280a6825f2024053c067117a2d3c2fc80a716a217144e18299025e1ae428d82732016190c40187f108de1dd40e2908f1e4e09d495287a50ed2123c1c582d70c4904be5a789c30532029c5a885c50bf205bc57d812f12c20cd474f884482df2d3c4e18299014e2d442e285f9071a09cc2cb82d710060cb41998b4d0c3229e46f78a14825f05945a789c3014e2d442e285f909d61a5c45891710fce1fb41c2838b0e861b648528059142a019623780652085029e0978609014d04be5a78afb222604bc4b0833502de2b3c4e185c9030208e48d4418192c2196c32e810103cd05be0978961066a2bec1c69113169e17e425586750ae60f842e3848d02de0ebc50a860b03662e641ef412fa52e04ae50a8109954209041548b4f13860a4c0848f071cc21754567410993860a4c1208309149606ec5a685bd0bb607ec5a586070a6e03c4053896121fe32d457d40e581ca085c10e8e4281cb2d64737408397160c42037c4bd09ed01b63b686d280d719dc72740698a2a15ea02ac05500a2088a033c12b00ce1f9c0348337054501a641880670fce04ac03488650cfe1a4c2e688e501d22342034c12b00ce1f9c956886480cf019c037874310f601a40368529084201ac10a884c80d721ec034806d109247d44ea406780d601bc0f480e5180e019c15c81ef10aa1cf409587c1010619c42b488dd030216cc095806703de07a442a86710ad2237433d855b0211020e174808281cb0ae4033810f0dca300a035c06f025e21bc3ad812b03e2234430587c110f6019c035806d065a0c5c18c88650cc20acc32c83c503de0424333857901ca0e1444d83b1059a0e62084c1ef0256019c0f4857901ca21542ba8385113604241d8412f8e8621ec034806d025e20dc8fa8814825f1d0c43d806900da0cb40c3884c810733b4095406f9152092c0cf87b500d601bc37c8247113623043058067010607a40f78b8511ae4a1c051830518ce10b4037806d0a8e152c7878b7d1ca6358c0978ddc848f07c40cfc7b500ce01ac037834d0ac60d7c37c8247107e211c29283d901ea0a0c796895102ae067c49242478e8621ec034806d0666061e0c3824686bf1d0c43d806900da210c19982470526207a1a6c8d10e8621ec034884d208620c2125c24b03021d0c426887b00d201b4199890084971e4c12588a8866f19f445a424b80de01a42ff844a825721ec0958337109904ae418812b066a01ac034806d05260d7c1a6824b0d6a05e438f87731f650d7e0e1812a869b1b3c3b88fb2825704ac40843378256204443d8335066e2304035806f00d222d424e81c30e350cde47686c70a421b52095c12b11d90bfe15c834c830f0a4c4184183859a34fa0c0c1f111a105fe0e7811a82574a5c095817f0d8e116426d412b82fe14b436384f506be04ac8af8183030e06042ac41878a5a457c03780690002061c09b8bb2830713d43638182830f01bc0348cd7030711fc2a8412b84ee13d40bf916101e214b4034806d0306064c0008deb0256061c2f18cc2830f01a403681870bc632fa0c3c4af115104ae037806919ae04ac64e418389ea01ac03681870302060c2f18cef1b6e04dc5f6418789ea14b494a418380d601bc6e68bf5026e33d20bfc0f10d8e060c19b84f505fe061c5c7845102fe2cb219bc183021e03c436385810e160eba0c1c10f01e217dc29686c7066e0d7c1c8817f03060e5441883b907360aa44649050877301a42108607055e1074031838b175d0e6e037806900da33142f18cbc872b01a4036805d10e620f44d0888310fa0ccc14988ad07bd0e4619b80f108b201ac03683910bc636ca1c8c06b00de36ea1afc6c70e15061e29681870ab10cde078860905ff1b1c27a852d01e2352c17f817f0ab10bfe035806900da328c2f18b2c84c713d43638ce70e9e097a0f9c029006235b47ae4145828a2d8c040814516c645843448309056e07b40f982fe828b2a9c13183370fe21dd43f38743028a0adc4e88a1d22a20ce41918227143a02643e78b60866f0f141614263878a098c161d1cb0d25098e3f88775028a2a9c4e88967143a0a4c4224145828a259c19b8aa70386098c3f8877508520d7a131cee31681051664a83c503e22d5c58385ff03ca2cbc0ba85311682472c1c2854509ce05141318adc822f08dc30581170586367c2f8438f8cd6128c24f84a106d63b1c3d1803485bb139c08c82dc8703) (ReplayFast.packedGroup 6 0x1f42fc8f9911ce0ffc025872710ea248c545851d06022a1a025c0191f4a09641288ccf1b323eec6df827f02e22452008c0370052000c0168ae11342017400881f115ae17e402582991282211401581cd0eda144c28c8ac70f82193c053404b80062a3a008c2cd006e00b4001802915c2268438282a9061e30bc68c8011026e1a5c3f88775211e2a3a01bc003151e00b4347800300522b844d08299006e3d1c73080190092041403e8fe902b609640f48fbb229226cc13c8ba3111900de016868f0a5a00a40018ae1056e0b3401b82a90406096412b80df03d207bc0f886c3077a064c7dd8ad70a9e152c78285f91f3224ec13c804b257e24a4675404b8c46058a01bc067059a000c4d0802915c20a64016852d05a230bc0638d190022014403082e705d604dc6f282df1c361a5c07282710fda1fc42a785491cda1b643ba86c31ce60bdc2fb81ab08da190423a86fe805b000c7a98ae2805717e433a829905f500a6001805d230e026401581f115ae185401483651bfa24dc0168a8d127e2aec42b8335192100b61b28003157a000c04c802b03e22b5c01483651bfa00b430a893703ca17fc543833507fd00b649981e5126100ae1b2918700062b8c00180990e0a03a456b83cf10120ffa014c003230e0f9200cc2a9061e3982008cd19026630ba001c00300220bc2001c00300220064345802900560bac83c402b8ac21a2c15b8df71e8e0adc37381f10982012c44983c10efa485c039402980321a2c00882b7048600a4373802d004222fc0f98eac805300ac00c801100060bac91c8377005100ae00c801100060adc01589d30d161b9c01682eb10cd00b67448c3f07e63a543a682ce80571a2c15b8309019a3c3438884bd0ad619c200cc04f01020adc015804f04b6000c01b82ef0dce00b41c28011009a3ab400c83b30a5e01bc0f4816f178a2b7c83986710a9e137c2ad818f06a6027406e87e70f8215e455281c312c5027655681c312d501be026809c806f3d1c016c02b009e096c008806f1d1230fc1f9802d006d01be001804f00220adc17786e70e9a0752027c0030142013c1778011056e15fc338806f03a9028600883091af500ae01580e90142043c0b040a1802203a4089402b80060adc01582cf05de07b42bf82b71c7622fc058811e8057000c7a382ef056e1b9c014c6c9009a0282001c01103aa013c18482cd00061a2c014825309ee130c01584090a9e3342015c253081246542a786d480531604027830900061a2c166801103aa13dc26186c30a9e00a42044003809e000c184802b0166004457b40b383da15fc02682b7073a02d41838fb90166215420f40b583da0adc3be88550ce100ae001804f06120134166801100560276384826703a900ae15b8ead009a1b9c1d9852f0032094c0f4861715be122c2044003809a0adc0018e6300060044015804d048607da015c04f0006006402682cd056e07a451f816f14c22e9a00cc04d005600640fb852f1a21000e02782cd06120adc0f6858103e202741f889a3045623bc2768002813b0044027830915ed013e0088d7a805b131427b4029878a057c5b140118022013c05a802906e2402415b804d0cd100a61b8802d20120adc014801b013a46d414f80af017e3abc183859b1a5631bc1da40b580220dc480482b7019647c405a40cb802215a48da404f8022077402740b5813a02fc08f404f86e20f5c01580af017e11f4637876b0c122dfa016c02d0ae2027411e8d88805b0f041b89009005a006c02780b5189a34ac04e800b173502d6027801b06e215a42b1868318a9014e0768a46805b0f0415b88be8023014c0198031056e00b41bd801f016a231c1ee80c1041e02fc8a4837d0d120fdc27b8529002102d60298c33056e0ba41be405380a602bc1eb405380a61df405a8cad090a0fdc61982e50612032a0afc5bb0b86094c068c0e913a9032e80483db09ee44fc38e8c0302d502d60298eaf07ad014e1fb83d7017e30cc184900909ee014c348834302d5014e0338c33061213dc1eb8467016a0a7c1ed913d20120adc18385a30412057c42a84bf02de07d4660864b13a62f7c02981a7008a031c06580d1080a31cc2498c7882eb301c15c8049060631dc194412b954a23dc54e410988560ab2073cbc5129d029e0978b5102562b3c0ba8aa10212067c0738b4b09e6029a084c12f16a205d434483091b6a042450a81f10101029e0538b2082eb05d40978b510256469c56741758a6e270c5258b4d03f62a840c38a79069e0cec19692a30eaa1dbc7938b4f1c6e16dc0ba4187830e28544e18a4b169a07ec0438aa1025e2d440958acf118606c45a580a716420bf416a8cc906ce38320d8c46b030f292c4e18aa1025e2d4408481ad169a07ec147817581d22d2a0b7c1ef10a904be0ba816f169e2a84139868f02562b3c5a5812f1d662c841c287ee82eb2a844e1816f169e174c13981f1035228520b7c9c301d22d2c2e682730d1e04ac5678aa1025e1a4c59087e712421f0457d85ff1b9e36345a6412b938604ac5a885d702de1a5c3f68735154205d450a829300c608920bac187169604ac550812f1642270c5a885d702de1a5c3f8877502ea258442282991bfa2d3a0bac12b16a2061c5a58aa1025e2c8413981750a620e147598421169d061e4e1812b16a2175c0b786970fda1cd403181f11542)))) (q (q (q (ReplayFast.packedGroup 6 0x260a059c3970ac6405c30381ed10be1ecc092821302d202cc1d441a7965e07ec4dc41858126340415e80330ae206120d1c2d105fe069c16886350356068c168863503560b741ad41a38d7219fc0a8902f0e0e17843ae87e91e76281c0d18b10835729d428d8a71001210b453e81f10149069e33f85c50d261fc43ba82d100120bfc35c81a70a3626bc7078a70834f26e47078a74834b0e1c043418b85a2062c5b1419f812601f20ccc33322da24e41b28a0283273cf4342407d800601f43bd40f581ea029a0c1c14f046e05fc08d85f1015615a49454167821e467455f816681cf19d43f540a3955a23bc0f88b5d01ce07046e883650306028c541418380fa0e4c0c140e783e22d740488533155a275c1b28b65183a17e42e48193150607bc90c82b901ce1f243ba836106720c8c11989e6832707c45ae8365155a028e19680a31aa22ab44eb867516ca17e42e480e70f921f143ba87e1211e2d240e0810f1ba100ae4b5802b034a2a0c6478aad066a185c73c8b4716ca30742fc85df14b2000c0498265166900ae556896b13ae029c6a885190a5610840158b64830f469c5a040d180060342049c1930c1214bc1cf924509de1d5c0cc81871b2e024a0ccc1871629064e1cf84f30831061e1cf852f0c12116c2158b43248a064c1d88043174e061a0c9c39f03fa12fc20c4187882a0e7c297890e830b076410941739d821a4a0b8c525014d05ae70380ba81a3034403081f10d1e03a40b5817115560aa4510829300cd05c603080d101d205ac34781f1055205c4185872682e30aa44f8829500cd05ae0f8899117ba057a068c061010e175c2e880d082c700641ae416185260a64500415f93aa06a44bb40618d1e021c09485cb001201841d7815f06163a0a0afc88f010d0186094800900c23b2404385cb00761a3c5ee830b0d263bc46e441558bf236020a4c67f146504e68908708825f001c52841298d1e021c18581b918c2272a039c54102aa01ca065c60710c2032a037d1a700dd047e2dd80868227158c303821301323cb409c80a4820b000c05440ef857e32b4191887f0649039e269857c81cb1a2c5d380ef01f6064a071c48d010d037e34491a48127024c0fe40db8c2240843c1862d0fed0006275810124f6111c00040819bea250a017c571005e08f416281db01ea43c2003c2d100762a9406f82d1007637cc4b180e3000e286c04089ca800f2c0428f858505a2036c2c282d1139614dc36e81fb000e29f416481b681b71a3c5ad8b5f18463a7c06d40e385a200ec6f980df0b0a19fc34780e506ca2d6c5af86930fe21dd406dc0db01c50396168803b12c637cc06f85850cfe286c1b286090d1e19cc5ad8b5f052e17f434988030fce18643a180a1025e10b42f8829d044e01e410a40df81be0394073882b15a9039e06f80e501ce33ec56a40e785a200ec4b18b010a3e37cc06f80e50ce6286c6aa80e70e921aec488802515a9039e03d8c53049a0a5c11391d316b50396168803b16ad037e33f82d100761a4c3f887750fda1b643f387b501be233c6f98b5706ba0d8c19c8bf9067e036c6e28a1b027a03945ad8bcd1db211bc925802c81cb18140b9802510ee106c1f3812e81bf19fc168803b0d261f9c3ad89cb16ae0a641498b5b1436474c17c8227062a29f206ecd2115c903360748e79235a1fd2065d293228102d61189211201d02ce0a791b715fe22040cc4087810e01bc059408795ba161400189a1147607ec00180b308b2021a045c0850116495c15f8cad198e324c0a78146816702d40598003151e0ccc19689f906fe29b205ac0b315c6000c382803b035d02ce57180b50166000c0df40b3816a2b8c3028003016502ee23281d30f9902de2e981a8816b2b8c00181f1134202d44f28a2b0cfe03a45708437255a18643f392650e860eb205acae3016a03a457040b59342174c0f8800313f228ec33f81a8816708a456b407780ea01dc7e740b1904a04a405d80c681431aa428c87bc813b039c4ae408190c63ed46234057a30e06d404081f1241a391c02b92170d8a02c468180a123da02740f681851bf628da058c08103e2330405091ed180e0bd434d88270151028636282e3089e40b204ec1f1016d020630686c50ca1015e02b873880e73adc719406f8d8e116481a406786163982030c605000608a201cc0e50071017e0a987670a4e167a02ec927128e0d1c47a4051867207e45d840218042013e1d28002804303a40f8800300420aa416690df03ea07b415b85610d16012c3f383c50ce600645c9804f00a2381c3de80419d4e180c0204051856e37dc0018021059a437c0fa81ed0ac21a2c29683a7197203ec42f88d918520dec20a404fa23a368445588d8809b012c3f386730f7a1aa4053404b878a1a5c3af82a30cf619f45a08569116e19e432a8003056e27041d28671167a43dc55f82a1142101062fe8b0a806f019c02f402d80ce4a92014c0670f15008601480210ac21a2c2d38f490e3a082c1e885610b4e437c3039017196233a402088d71dfd00a62b082430d16181c80b81b50582221407782ce8043158434583d10b4229bc581401982923f5c4f8829912ed004630a80a68007000c18480188007000c1f28010803300a400189a115c200442e48ad7004211141084011800600a457089a1056e00b43478037002200640f882cf15ae) (ReplayFast.packedGroup 6 0x125c04485f9011a139c29a85951f91023648d82ed00990226053804b0fce1ed44a9878509f9020630b8fcf04aa3c3a039c52b08563052028c19711b100f611a83ca805314bc899401d8036185c21688d700e63c3c0448424800f0204050811518b2039c02587ed0db200745e68006803b039c02587f10eea1fb436c87350142020401e843501a20f8462c8115003a006495e836304ea06740038ed908de035c247879b00520154416400781ce02843008007010200f4068809300a20074599810b011a029a08ac12b014e0454003805101a202360a8808d205e16aa095c11501ce020400e8573027206ca08ac0810079039e0408009007903661489260814327c405080d107c2020462c801d1442006442589770bf200f421a80090126012c3f687f1140e1b643ba81c50dae425c02c908f067a033e2378f670059028602889e281030264003403d800e00f4040804b0fe21dd43f686d90e6a1f9c62c80a1153a0aac54b40a198b2028458582ab1665028606883e10142281414b8bcd1db209ac369846f01ae123c13a819d0f3600a402a881c8143014400e82ab1afa283400c83d48103014403fc0d100bb406c0b3403d98b21a3c2b98061162a007401e87e70d2e1a4c50386550ca6017408a403d807a1a3c185801d0ce60aa402e87bd00322e2a02ec051069e01748fb81431b610176154868f0616006472d403d8c0217e404c8a20800f00ec00e80d1000e024c277803d1816012c3f387c1078a19cc2be838521460284053403d81a2001c0498573007a17fc040403d8ce6007401d83c500961fa43f387c1000e0344049857d00ba252a003c03b00961f9c3e083c501ce036400388ff0256424c6858926800f03642b98007003a242c01d804b0fe21dd43f687350fce1d0c3e083c50c0223ec8499151213a3ecc149920f20860b842bb83d50492087c01e80cf00fe157c136872d0409036601d804b0fe21dd43f383c500a2055c0b180d902da121c0a0416d8a3a26e20b1c03b01ce058c28e8a0c82c701443ec804b0fce00742b986730f7a28346aa8a110c8a3cba0abca9d0a3a27c4095c04b0fce01445bb8a6681cf039c02892250076012c3f3801d0a6a445c48540e7814e00ec02587e70f8200742b980e70366363466c40e7814e146402892250076012c3f387b50fd200742b9814101ce01344f18d551442283409f86f9083631f2028c0510a5a05b4028852d084200741e0819b00961f9c0d880a70d5204ac1799117144104ae00e805102ae0f042968421033615cc0d880a70366034402587f10eea145428b812b0c122ce4007829b0672058a095c9fb02562ba20d9c9ed02162a720d8c15306de2c9c52081db06921ecc6d3419b80a2055c296842117ba0bfc2b98009142e007405386a9223a32220abc0510d1e15cc0ab8b1500c1055e09c80510a5a10842b98a1700a20344277804b0fce1f040cd40658a123ad4445405f942e0132028c05100ca017a09cc09301a1019624f8529007615cc09c868b00961f9c3e083c501a205143ea901e80bf01442b98ebb02c101761c283890d2a021c85480a680a300ec02587e70f820f1403282e102ae18046e78051153a05044628d8d0256251a028c03b078a012c3f387c10aee19542ad857d1b9e0b8415f801d0ae619cc1c687bd118a313c655868b1b1a017c338805100b9055e01d83c505c2012c3f3801d0ae6281c48281571002240c3f189fc82af142486b406586ca019401d804b0fce1e9c0ab803b00961fc43ba801d121606c454e82af108906c602587e70f4e0f1411790370bf2283a0abc8f112de40dc4b8406586ca00ec00e860107fe00ec02587e70f820f1403289531a16424a032c03b025613ac032412b80961fc43ba87e70e862a7413583390e2a089c3e740658d5e007406883e10076180402587ed0db21f9c3a187c1078a33dc00c8b1b11f6284c86d80652125042e27c85150099017e00e84ab00760f1402587e70f8233c42be851311ea1084095401d9b4a381c0d8804b0fce1f0415b83c5003a1adc2b9810b1eba329c7cc8577028a156c34586710952055c02f410b859a042c0d882b70d6e15cc0fb81d71f32213c0a241b18ae61a3c01d830b03620ae417f8c072592329c02481f703ba365445380c1051106c601d852d02da002400e832f03ca277a00ec1b101a21adc2b9852909de05840b6801d0d26428c3f38385249906c633e90f7066628420b6c42118b1058606884ef202a0b5200ec6b70ae6007434987e70f82066c63b87f50da104ae25585cd0ae6285c0958161036e1b5c2568e9e828717342b982d10cfe0974030803b0a5a108434987e70fe21f043ba814302da285c2be81b103660e34197812b036f05841ae41b393be0abc1ae8a9c83630b445d0838d1b5d050e33f85cd05a200ec296857308421a4c3f387c100c20974672816702862e840d58dae8287173433f825d05a200ec29684210d261f9c3e0834f1d9215f40a182cd1cf5050e1c285730d1e173433f82d100c200ec29684210d261f943a8860b19ca07a40f7834f061634fc16780310ade0acc1bc82db1046095c0a141af8ae6156c2b482bb0aed06ae2ff8b9c82d317e433f81690532190c95687e70e861f04168803b00c2097453881ab13c6410c2219092835729c40b48ce502ce079453a416789de059a0b4c9850b8a)) (q (ReplayFast.packedGroup 6 0xcb4137405f8052008402f8667000e04bc2b4860b0bda10bc21880b90462323440b85270f62053406180851901017e2b4802901724a4c2d34029856e00a2028c007142e012c3f887750fce19cc02f87bd15fa018450d402980423634003802900a2285c2b4868b0ce2012c3f687350fce0f14004867305521074067808f1eba329c35e821f03f203ec1e080d10d1606c42548bd102c20d241a5823d125e072c2d740cf800e034450b804b0fce19cc57e89bb0f7a033c02e8dac819f001c0678d4315a1023e72e8007005200846c6841d055201440688a170ad21a2c338804b0fce19cc7ae8ca7011e03ee64390ff019e350c56887bd1ab62dc2067c007190e257402f408f836212a4277818480a3363406880930c1200a42b4868b0ce2012c3f686d9078a0084004800700e601446368cae80a3186450d846516b500a62b4868b0ce2182c40b80cf0016014425180930c42090c2ba808f0051014608580cf0042034400383650a56205c30585690d1619c41e280730c36014425480fb01ca2444663894f0229039640b856901220392028c03d00a1042e01085690d1619c440b8007022d033e40b85690d1619c40108007019e042c08bcabf1621033e01088170ad21a2c3388007157e033c641410b8c16042c1df862f0ad21a2c33880cf08c608c4083881700422df408b852d111a1ec40ca8191059a3b9a08bc5690d1619c40678021102e2afc1ab8107000e2bf41e281159256435c088c0c916b5042e2b4868b0ce2033c9048eff20d1041e3388c930236482408d82372209033e2b4868b0ce2129c40b81e903de2e8a065c56900ee02b405e82311081008601080cb019e07c4004868f05520c2c5db40cf8c4e034486f82ca814325a45a2903716650236867890a8113001c594407582220342030c00706de0ce48a88aa480b30e94068403b83e225da004c0d10d1e00240f881f503da03a44ea803b0616405c6ef899100b219ec2dc815e80b3181c06889d503e20aa44bb801912fe27444dc83330bfa2e2c33f90df20964a0405988fa807700244c880e903e200ec01089d0807719ec1e2815e8013272c003c0070012016401d866b0942127c3058074807701642b9868f0112018458a803a811302242ff8059078a012c3f387c101a215f41c2901e811302342e285f90012033c01d804b0fce1f042bb855b00b2001c30580890942127c03ac21306d601d40b74089811a17e42e28009019e00ec02587e70f8215f41c280a1122e379c28980590112131a073ce03174d033e02c80a1001201fa050c009011a2bcc003860b0c6a016400485730cfa14a41ba80a100c200ec08b84ef0aca0e3c8ce906f18f60dac083889c814318d4003860b00b20dd4294823700120afc89290f3198e02842b2808b071e053c1b58c8b224214ec73440a180b227247598385203e0342046c059001214a42108b0a811313bc0684059800e016401d87b718b2022402c803b000e1edc0048b0b00b200ec003837f0112002402c808d145a050c4c5408d8bf2022402c803b000e00241208a3d0cfe1a4c3f387e50fe21f043ad87510eea0dfc5388dcf0701022602c803b000e0dfc02c808d0142146c0448dc1065a052434982ab0fcd028604680590076001c3db8c5900b22a7419686ab0bfe00ec00387b70ce605cc3f387e90f7a0edc0538a4303462cca046c0590076001c3db8573011a2a745138a7302d22602046c1e500b2022601d80070f6e316202cc3c500961f9c3e0808d03560224003860b00b2023402587e70f6a0f140048ec914e2028415f8cc7027a0b84559894b0aca060c8b280a680b31aac046808900961fc43ba87ed0db21f9c00486731d92028419687bd0a362bd444b80d909d6071406889af07c2016417b8f27019e45c2050c08d078a00240f28a96811b002457680090112023405082bf000e055402587e70f6a1f041e2860b198e159409e8183223a029c20d865f0aed036e14c89b8814302847028a9c8143012c3f38089001205543e083c51b9e012c3f380891afa19cc3f483b7014e00240aa87bd153a001c0f78ce5056e055402587e70f820f14003868f03d215f40d788d9087e1a2c59589b5125245c2046c0890012055402587e70f821fa41e280070ce60b842bb8dcf0ab602340f781e901420edc3de80a70a3e2314130880b0b1d028648c808d878a0224004815500961f9c3e085770ab6373c00381ef03d205143458c7102b9022602587e70f820f140038089011a02842ff8dcf114a0adc02587e90ce6185405386951232036c0a240a1811a0024576408d8112001c1e2804b0fce1f0400481ab129618546c680a7224e433a044c7b7000d0206470841280130d940688093000e002402587e70f820f1430b868f06ea022403981e901020234118823701420e141d180e7084e10b42278453022a042c3d88898822b24a45b689448217489405380d10126002402587e70f4e0b4c48c853521b23a92073c0070c2e002402587e70f820f140c485ec81431bdc9478414811b185c03988e10172156c3fd84148103185c03987c1251637a4040900f082a0e1422985790ab63f3a040c5e70bd20202044c00703de001c0688009056e185c1ba868b0ad219c40f48051012614ac0398f11006a03ec6638321000e15a4068861706ea024c15b868b0ce207a402880810836) (ReplayFast.packedGroup 6 0x45fd408f80022ad2046c00115e102260008c8e810b00044ba40818002307203fc001240501de0008c6a80eb0004474407380022a52033c001161101960008a3080c300044eb405f80022ab202cc00116c901560008b0c80a70004541405180022d1a026c0011669012e000896a808300044d640378002263a014c001136d00960008b30804716d404340218002296200ec0011445005618f90e68013127c0534007857e19c2000c02103e2034400a8001000e024c03f4007800e000400e8b570046005453e800900422a940f787f10eea1edc5ad82f703820cb433d8afd01922c448088dad03d216746e840238042000400e800905861edc94f40138c1615c46468235016a004a010c015000e008c010801d00122d5c5288a7d0dba2a92011c023202e008400080150d1e277459b40238042000406880b30369008600080990046009401080150002002400389bb1b5a0142012c00700460074347802100961fc43ba87ed0e6a0f1400a800102ca002421a860901a23be41f089bb0552107402a8e6d162239bc2a785471bca4ac406b846d091e1e6c3d080370e46071c1ae833d14f9008e00e80150046177405389dd0002029420d86070ac6081c80b802100961f9c3da800901a20adc0fa81ed1b56217c3d98b870742374c1548e3b251e00945d8841301fa153c09e86f9055e221a011c015003a181c2b18207000207d40118113006600c46e980bd1ea202f40129149059a14b48aa4023802a029480b80010862049442f402180420004086801b0a62005406880930046269a010c00101320004298804b0fda1cd41e28009000e0164154841d01a2043c049900522aa089483980b0802b00040688015202e181c29681f503da008408483a10b223d2c3d980ef1195008600a80d1000207c480b81ed0a5a00840ef8884804306d400ac02100520aa40038029003a1a3c5af8021002a1074033402981320002010c01506fe000200ac001003a0afc44a852d084200a40108565046e022c66391251916053c00a4021800214b421083c5000e0082014c0010a5a10841e280070c16008620e82a91cc20b3465580c6802b39c4945815b039e035467c4001802a405c0fa805303da03446ef81f1009a241402080210002007401482a9239643fc02587e70f4e0f140048e07003228145088a07141a3e7484b909108862dc2026c041005200540f8804b0fda1b643f38743078a05ac00440418002005401481ed202e07d40688ddf00961f9c3d380a0804b02f45bd83828043000400a805303e2010200ac001000e00a402587e7078a19cc00a8021004a0aa420e8c8717261ef2012c01d005200941e0800100a60adc068860b00ea495c11b83491ce219942b78aa911c21052010c025078200040298021142d009600a8001000e014c014804b0fce19cc4958afd0f7a17dc50b8375004301d40038110802b00040298029078a03440038ad1101a2a4c0108075129a0b3447e4001800207c40038dfd162200a402580530002185400a81f11bfa0adc663813d000e244405386c9013a1f9c3da87a70ce62ca41b682d30df2037421d8df30f79005601480010c2a07c400386c9013a24ac02680a7003a0344029860511c637f421082b703de012c3f687350fce1ed43d383c500122c44012805f0cca15bc55480810a9a2ca41b680dd05a610ec22384410df204f400a85e51a9a0a349658225026632ca02fc6050052000402980d100961f9c3d381f11bfa185405380070d920274495804d162200940f48213068a00c477f88bb08290096302800704a209546a685e901120db41698be901b9000630280530052012c3f387a701a2001c0748ca70842009443b8513014e03dc0668213123a19ac332870900920134284806508020002029c365000e014c0f8802901a2024c02587e7078a2ca45ad8963019237cc117405381a2024c014804b0fd20f1400382a90032017c5878b9300a5017e703852b01a2024c014804b0fda1b643f387a70e860f1400e8009124a029c29a804d239627d404680bb0141014e003867316b6286c3ef8962807b0a4c5174029807a07c400e914b001200a452a8a3313b217040d480e914ad00a601e81f1003a452c00480e9003200a45538a1d016e2d82014c5c103f63edc6234001a1fe001c4ff8001120d0086568895d09de348a00ec021005200f400e82b900c100760108007005204a46c6801d00a61a3c02f8b1516222fc43f687350fce1e9c030852d121a291450b80090552107417f830b059e05d46b280ff160a174c11288030c861864096885c80c3008400e8053000e00a40948d8d142e002457e805d16b62c442e980611376435a030c02100a6001c014812900ba008402980071b59017e01080290079014e00380210052014c5fc8021000e00a46c68053003a1a3c1a782a9083a0c2c72d405380a60084014868f13561412029c56900ee02b405e823b1081007600e8def0c6208dc0148504803b014c00e8021000e00a41ab836b00c22fe402f860b0ad239642f640618ad24a4c10686310171017e30c806080a700a40108007025200f4065800b102e182c30d87b100e637440298b74807b001c097401d902e008400380290252017c065803d0a4a2cfc0cb801d0069017e0108029000e2fe402f86190c4e0186004800716b629f45528ad51846))) (q (q (ReplayFast.packedGroup 6 0x19d403b80890d761dd40e1808106c5002e05a8675009600bc02a4007820a39ea000c01100b20134000804b00be19dc0008077002200ac19a81010016001c1548085001e01843f98083059a2de2007c3391b8a04f4000807700ce0142005c02b01122acc3b6806105322112000c0290002017c0158011009a0154005801d052e027c28d86770a5a007c044806b0ffa1dd43a487ad0da607041278079032a03fc80080508017017c00a805301120cb4035877501960f7c36c851b0cee01d40308081004a3c9c8478d450c8211bc016876903e2189434080b480030004304802b0022008401480130a5a0dd40018b39001e00cc0018609001e2ce45d3800b0ad21a2c30e86310f623b941e682430226042c0328fcf082202b41e980ef0205004e0018609001e2ce42968cd1006a00dc0488013208e22642458826806f02cc05a855d16be02143eb8a64806b3144001403381ca291a014c01100b1000630480008043008400f80528043008402f40258b9200ca010c021006a00dc15a832d061a01fc00880250082010a012c0110a36009401482990087064c0464037861a0d3c03f801100560c2c5ca808118bd00d6186834f00fe00440158035014602141548510806b0c341a7807f002200d430b81f11c220c2c69f839313a639ea01ac011010a0134030851501163a3405982270ad203d2008c035002a014c01a87b7002200d40f88b13016a00540528089005601dc3fe87ad009a012c24d813f020200dc281823f1042106c0e083850162137c0694011802200d61b280990142018400e804b01d2015403d805f0526013401580b501623b348c087490cb601aa015c035005602f2019c1f1016900ae01a8033016a028c0154035806602d4300801c806700cc0748058806717e405a81f10c6a033a018c11b023e021a017d0ff0065006e00d812b027230e200dc12f187d005605d8007802a025c15f8cc7000e03b40248030800f006c6458237012e449492b8339057e331c879860b03e2005401782e91e0a056c7f28121000e15a45af80e0805f3d1c04b401b812e005400d802f1e8d00c615f8cc7046e4494879860b06ea051c0bf8e710242039a017c2bf198e08dc892860b06ea03b43728043006a051c0178e710d16041a00dc097057e331c11b91250c160dd400a8045003600c406e809d012a02bc04d409d83e202d400a802a808b08dc00a8045005e2c944ab4045857e495c1748107008a051a04bc0970e7a46dc00a82370c160dd40238d79008a00bc59282c7006a364c66340978e7a46dc7408c8a80e3012c19a805e80cf05dc81b406582e2042c22d40378cee029a019c07b055202145b88780803f00043038068800300cc00f877b012e019c19980370066007c032806903da01c43d982cd00fa0684000406780be025c0198059052e019c05b804d0a2a19dc354857a8067489c034401f857e007c192833900ce02dc02685150cee1aa40558096803f019c05b804d0a2a19dc354801500e201a404b814f017200cc00f80030ace021402f83330af627548b68109013902e60a7807110be01a205bc53100e201a40fa8719009e043c1ce81ed119502ae02c86f300bd027e199805e80d301a43048055013e145c3548061012e02d433a8015016e017a034c0ab00aa46b402c809700be0a5c19980670d5202d433a819f00d20132055c0670a2e46b402c809700be0a5c19986a9016a19d42bd40a78a2a3bda04fc52d002a036415c83270651026e3948fe4812f005400e4073852e0ca41928227067244e2033c0d900cd01c6414837480cf0f0406886c300e2076c03380730cde03541928329006a0a045f1407381a201cc03381db002a029c08685470a96042c0c8818f0b4a025c44f8035236e03ac46a820080e719ac336809b021901c607b80fd0221019e06b80fb021900563db852d078201cc0a5814f0e7a005418e860b00ce0d240388c8b1e0a16fc0a38e710d16050c08340678c160f04723824500cd01ce6e28073057e331a039c073039602ac1e08d7f15fe19b418d809f017102ae0e480738a5a064415c8e5480cf02ac3c8404180ce01cc14c80408223036406881108287024429986170a8a07bc0f480351bda01f2067c01d0bfa0162004c009019e13220a0cb5f234a1a240a0897d14a617245264141828216f42db8a4e828327542d8897a8253047c09489d4825f04bc74940878816021a09cc3ed010d04be1f78086825b101c043412b87ea021a031c063010d04a62e18086824b173c043411b8786021a08bc5d5010d04562e38086822713e425440a78a16029a088c50d014d043628780a6821710b405340fd885e029a07dc431014d03de29f80a681df150405340dd82b2029a06cc153014d035e25280a681ab129c05340d18a4e029a067c523014d033629080a68187180406140cb865a0362045c32d18b901c6038808a819313bc16a40c386660eaa056c0ad08c102a6001807e80ef032406580c30126000c03f834f010e02a403b8c308197030c049804b0a32029c4a8807c8193012c28f80548187012c28e804c817702ec39e40bd83e202d42ff80548177335405d834b054a031205dc2a50d9208b41aa889511210006000818a816f00040cc40b580022d72051c001014500ae000802a816700045b140b1800222ba052c001066102860008908813b) (ReplayFast.packedGroup 6 0x2c72012c027023236746b084e3034d00760008019000e0ae43e540198042001c0078001008207c401e80190012009c1a78025006a19dc2718a9f003a2b9c5778b97149229dc1ad8286806b009c01d801a804b009c2e485bd0096138c5914019800200f40f880310082001c1a7800f0032349475c928502821cc40254019804e2e8453f8bf9163a010a008c0070b9207c45fc400f801e001c00989d500220016002827a80230094412400f800e27541a780510022056c00780410062209a007c007001d000600c82a900ae001c01a82a90002008402080310282013c5a240358002008400382a9006200d400c80490282012c027c119009e138c68b92851ad1013e01382a9000e00946708c19009e2e84689404b803a16c42de89bc8093346473792851ad604c461740018002012415480090032014a024c027055200040248a9d153e138c0048019008200c455385bd1cdd012602580010552001c00c8049069e00240128d191a2616f401a8a7e8093009c0278055221e016458c805b0092256c33b82b90af601cc28a80d880b700945bc40598012013c02a8119006a29542de8057804a346202ac02519c1012e01382a9000e1ae41998009141a00648878da51422138c8008013009e1ebc6ab8d6b0e1a086c09d4011804a0044689400f801e2754031804b00a34744555404b804a2f0a000c00714ae0004010802700620aa44ea8013009e2d1408c804b09c62cca025cd9d1ad208646af40019556008400091d1004e008400082a9069e0144012804b1a250146010803100020aa41a780251a4a344c22f805080a7018c08b8c2e803f0dc400f405181d2138c5074027804a009a005c1e1001500fe01f800a809f32ac005402b8056002a026c007001d00be164800a8047008c016802e80972a7422f92b6809317f40e18ab300d9011612c8e468037006c4aa40439b5e28f2000c0df000101060378000807f0d04000403d82fa0002013c027000100ee94b8000806f03c40004035a34e0002019cf45000100c627a8000805f1a7c000402d8d8e0002015c69b000100a6344800080471a1c000401f80023c5c06080af02b61214195401d830e0002009c00718b50026000883313221b1c00f89af003a272c01186a90cb6197435780cd001226e41c68013234e00ac4e889d50b622db40f387c70f921eb43ba84b1026a1b5464f40138046000c24340098026008c3548009004b0b3400540238002007c4d7801d139617fc33a88331322002c0038029004a26e40118105019209dc47d81c30e060ce40bd91f6805700043028262804b12ac01284e3138100a600086c713223614199852d0daa25da012c001003a272c00f8013000e26e44d7838d0052469c4e8855d0a3625fc0128987056a198c4e040258002009400e89cb003e004c00389b9135e0e3401491a713a215744bf82b9050a2c5c5ea83711382046441d8d8f0b1a357a012c00712fe007c009801d1372272c4d7838d004a0ae458b8d9b1b0d00961a780248053000c00791c5075e00968fb8ea2803b007400086c70d5203340c0401d800200745e389b91382126400f89af0a36015c4ea85fb132206d4303838503e203c4271847b1a750076000801d137214a438740238002007c13e401d8002007c4d781a50a361b1c00984cd13a2015c09489d501c617ec4c8801d083611243cc87dd1db200ea00ec0010ac6181c36384cd00ae32c435684ca8027000400f89af0d8e137c27a84f1138226e428d81a500b61eac3e287870f2e1b6400989cb00ae181c2b189d50bf6038c2248031083627442f68687209611cc81a8ccb19d22e6c0f140138002069428d89910bfe004c4e881ad0ad227540718115003a112476c80870c32106c4bb83bb0e8e0dca00fc01f0043000422c800a803f09a4000401d8bf2045431f401b937200040038a4316322a7419a800b020a469c0e18119007e006c16c87550ede3c9c1b08b33051a0a4c66a8a0c803700040058105234e00fc27a8ba118b632ac6a4899b104d005630f8f048027008c38b40119a4e08745e1400f80060d3a005c0011e0e002c003800323ee018c0078bf9024a30fa007c0010016001c00191f700c6015c0f8806f05522fdc29b8a7f184a03cc14a803c8017001c005834f236e301c0078001000613d415c80070d8e03e42ac400f85720a9a005cc31001639dc0968e7a80173c1c00040079ea60002001c00108b2000c003801b1d11001e0008459000e006c0008459000630d2003c00108b2000c095812d1d09000e08280010572301c024800318b60f04003868707ba46d405780c51cf9001e1be84830c4244f405f8d751361000600381f1000e03a40008007074a013c04282a900fa0c2c054872a800f004c025807100ee02d400880550bfe001c02f86750002002c43583510382005404480530ffa1c0c38f800f003a01ec0ff831302f1003e0008dfd0017004c008800b001e0072005c0130482002a00ac0130096004402a8001002a007403d852900ee02d402f83850186108402c401380d20004003801100b9001e003811d0001002e008800a800f01f4001834f000d0046008801f002600540008093000f02a44e980068023004c00a80010126004200fc0130d922f1400040138002024c0828365010a274c47e401180060d3a007c05f002a012c052808f016a)) (q (ReplayFast.packedGroup 4 0x10401f852d001e29fc015890d0b7a33aa006c0050002001c07f803f001e00ac1458c4b203a04cc6fc4005801200040068299000a004407f8013002a0b7c0208007005e005c2de811714fe2c5c0188018802f407406340158026001c026834f05722c5c00b40138082001c29b4011801a0a64002800101fe004414c8007110e37ac296818e8023003414c80050002006c080800701fe00bc0088013162e2282008c34f183637840998c26800b005400880070002011412c801b0202001460d81230069004600080ff0552374400282b1006e06340088408802b001c0008025002900360038001003a009c028800d051a00dc012c03f203a00ac0124037800e000407f82a9069e3744158818d006b2ffc093813317b500360038051069e01040064027800203fc001c00700060ae40098b17000a005e0188016803b000400d810112d1001600380048037006c0138a9d01b62cca00dc027000200fc015801d0036009601b820300310076013802d000e06f4296801a803303fc1ac81372119003e0138a9d09c62a7a000c035001200740008019001e001c00182b900262c5c01881f1167a2d5c52885bd004900d6007801d0032000400382b9162e004c00180090b9200c401e8035153e0a640238048806b009c00485c9004a29545218a3d09c6) (ReplayFast.packedGroup 2 0x184df000200840118aeb04bd000e01080310042008c000803300520024002800b0072000c20c4005882e0082001c02d003d000600080ff000e000c02280150011000e004800101fe000c004800d000203fc002800700a2006c0808c1b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29253 : (runProg 6 (evenMask 217) (s29253,get4 s29253 0) p29253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29253 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z5265,Z941,Z941⟩,⟨Z1834,(R Z6786 u68 68),Z1834,Z1834⟩,⟨(R u62 Z2790 62),(R Z7472 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,Z4474,Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5585 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z7744 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4925,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1390,(R (R Z5742 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2332,Z7076,Z2332,Z2332⟩,Z3390⟩,⟨⟨Z680,(R Z5105 u84 84),Z680,Z680⟩,⟨(R u65 Z1704 65),Z6327,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u82 Z2605 82),(R Z7263 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4154 u84 84) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R Z5311 u63 63) u127 127),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R Z1895 u53 53),(R Z6826 u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7590 u28 28),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4568,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1207,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1207,Z1207⟩,⟨(R u121 Z2117 121),Z6919,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7771 u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4978 u63 63) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1490,(R (R Z5767 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7137,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3469⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z6714 u68 68),Z1750,Z1750⟩,⟨Z2658,Z7298,Z2658,Z2658⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4214,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5471,Z1076,Z1076⟩,⟨Z1936,(R (R Z6847 u28 28) u68 68),Z1936,Z1936⟩,⟨(R Z2900 u64 64),(R Z7624 u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4647 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5667,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6976,Z2171,Z2171⟩,⟨(R u126 Z3207 126),(R Z7808 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,(R (R Z5001 u63 63) u127 127),Z615,Z615⟩,⟨Z1574,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1574,Z1574⟩,⟨(R u112 Z2431 112),Z7175,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3524⟩,⟨⟨Z758,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z758,Z758⟩,⟨Z1771,(R (R Z6738 u28 28) u68 68),Z1771,Z1771⟩,⟨Z2675,Z7363,Z2675,Z2675⟩,Z3776⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4359,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1129,(R (R Z5512 u96 96) u107 107),Z1129,Z1129⟩,⟨(R Z1974 u104 104),(R (R Z6867 u68 68) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2946 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4722,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1368,(R (R Z5706 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2245,Z7042,Z2245,Z2245⟩,Z3351⟩,⟨⟨Z650,(R (R Z5035 u63 63) u127 127),Z650,Z650⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5867 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7225 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3608⟩,⟨⟨(R u65 Z851 65),Z5229,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z6759 u68 68) u104 104),Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z7435,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5271,Z958,Z958⟩,⟨Z1838,(R (R Z6791 u68 68) u116 116),Z1838,Z1838⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7481 u104 104) u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z289,Z4494,Z289,Z289⟩,⟨(R u71 Z1175 71),(R (R Z5589 u96 96) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2031,Z6892,Z2031,Z2031⟩,⟨(R u121 Z3048 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4935,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),Z5750,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2342 u125 125),(R Z7097 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3428⟩,⟨⟨Z691,(R (R Z5115 u84 84) u96 96),Z691,Z691⟩,⟨Z1724,(R Z6493 u28 28),Z1724,Z1724⟩,⟨Z2620,(R Z7270 u116 116),Z2620,Z2620⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4180 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5430 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1902,(R Z6832 u68 68),Z1902,Z1902⟩,⟨(R u117 Z2854 117),(R Z7594 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4587 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5650 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2131 u107 107),Z6926,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7778,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4982 u96 96) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5778 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7146,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3501⟩,⟨⟨(R u7 Z723 7),(R Z5143 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R Z6720 u68 68),Z1754,Z1754⟩,⟨(R Z2662 u116 116),(R Z7322 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4243,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1098 u18 18),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1945,(R (R Z6851 u68 68) u104 104),Z1945,Z1945⟩,⟨(R Z2926 u116 116),(R (R Z7650 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4684,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5677 u107 107),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2185 u122 122),(R Z6990 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R (R Z7825 u104 104) u116 116),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨Z625,Z5010,Z625,Z625⟩,⟨Z1590,Z5825,Z1590,Z1590⟩,⟨(R u112 Z2487 112),Z7189,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3534⟩,⟨⟨(R u112 Z788 112),(R Z5181 u84 84),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1788,(R (R Z6743 u68 68) u104 104),Z1788,Z1788⟩,⟨Z2679,(R Z7368 u116 116),Z2679,Z2679⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5521,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z6871 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z7712,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4729 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,Z5714,Z1374,Z1374⟩,⟨(R u12 Z2257 12),Z7049,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3359⟩,⟨⟨Z654,(R (R Z5055 u63 63) u127 127),Z654,Z654⟩,⟨(R u1 Z1666 1),(R (R Z6023 u68 68) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7244,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3613⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5237 u96 96),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1822,(R Z6763 u68 68),Z1822,Z1822⟩,⟨(R u117 Z2761 117),(R Z7446 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1846,(R Z6811 u68 68),Z1846,Z1846⟩,⟨(R u126 Z2813 126),Z7575,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z293,(R (R Z4510 u63 63) u127 127),Z293,Z293⟩,⟨Z1191,(R Z5598 u96 96),Z1191,Z1191⟩,⟨Z2053,(R Z6896 u104 104),Z2053,Z2053⟩,⟨(R Z3092 u64 64),(R (R Z7759 u28 28) u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4965 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1459,(R Z5755 u107 107),Z1459,Z1459⟩,⟨(R Z2347 u125 125),Z7112,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3443⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1736,Z6511,Z1736,Z1736⟩,⟨Z2631,(R Z7276 u116 116),Z2631,Z2631⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z5441 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R (R Z6839 u28 28) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2864 117),Z7599,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4614 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5654 u107 107),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2157,Z6940,Z2157,Z2157⟩,⟨(R u62 Z3183 62),Z7784,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u12 Z555 12),Z4991,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 Z1510 62),Z5786,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z7154,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3508⟩,⟨⟨(R u71 Z739 71),(R (R Z5148 u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,(R Z6724 u68 68),Z1760,Z1760⟩,⟨Z2667,Z7329,Z2667,Z2667⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4322,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1103 82),(R (R Z5498 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1956,(R Z6857 u68 68),Z1956,Z1956⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7673 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4691 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨Z2196,Z7003,Z2196,Z2196⟩,⟨Z3322,(R Z7845 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z632,Z5016,Z632,Z632⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5837 u63 63) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u112 (R Z2501 u104 104) 112),Z7196,(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,Z3572⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z6749 u68 68),Z1794,Z1794⟩,⟨Z2683,Z7387,Z2683,Z2683⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4420 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z6875 u68 68) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7729,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4904 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5723 u107 107),Z1378,Z1378⟩,⟨(R u112 Z2280 112),Z7059,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3376⟩,⟨⟨Z661,(R (R Z5064 u84 84) u107 107),Z661,Z661⟩,⟨(R u65 Z1689 65),Z6059,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7251 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3617⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1826,(R Z6771 u68 68),Z1826,Z1826⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7451 u28 28) u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4140 u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,Z5301,Z977,Z977⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6816 u68 68) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2825,Z7584,Z2825,Z2825⟩⟩,⟨⟨Z297,(R (R Z4550 u63 63) u127 127),Z297,Z297⟩,⟨Z1200,(R (R Z5608 u96 96) u107 107),Z1200,Z1200⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3104,(R (R Z7766 u28 28) u116 116),Z3104,Z3104⟩⟩,⟨⟨(R u12 Z503 12),Z4969,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1472,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1472,Z1472⟩,⟨(R u62 Z2358 62),(R Z7126 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3449⟩,⟨⟨(R u7 Z707 7),(R Z5132 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R Z6611 u104 104),Z1743,Z1743⟩,⟨Z2652,(R Z7281 u116 116),Z2652,Z2652⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4200,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1062 117),Z5451,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1928,Z1928⟩,⟨Z2885,Z7612,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z328 71),Z4628,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5660,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2162,Z6965,Z2162,Z2162⟩,⟨(R u62 Z3193 62),(R Z7792 u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4996,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1553,(R Z5794 u107 107),Z1553,Z1553⟩,⟨(R Z2423 u48 48),Z7160,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3517⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R (R Z6729 u68 68) u116 116),Z1764,Z1764⟩,⟨Z2671,Z7347,Z2671,Z2671⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4340,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1115 82),(R (R Z5508 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1969,(R Z6863 u68 68),Z1969,Z1969⟩,⟨(R u57 Z2941 57),(R Z7683 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4704,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),Z5699,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2207,Z7024,Z2207,Z2207⟩,Z3335⟩,⟨⟨Z644,(R Z5027 u107 107),Z644,Z644⟩,⟨Z1608,Z5860,Z1608,Z1608⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z7217 u28 28),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,Z3589⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5221 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1814,(R (R Z6754 u28 28) u68 68),Z1814,Z1814⟩,⟨(R u117 Z2746 117),Z7417,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3829⟩⟩,⟨⟨⟨Z247,(R (R (R Z4466 u63 63) u96 96) u127 127),Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R Z5565 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R (R Z6883 u68 68) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z7737 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4919 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z5730,Z1386,Z1386⟩,⟨Z2295,Z7071,Z2295,Z2295⟩,Z3384⟩,⟨⟨Z676,(R Z5090 u84 84),Z676,Z676⟩,⟨(R u65 Z1698 65),Z6127,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u18 18),(R Z7256 u28 28),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3632⟩,⟨⟨Z917,(R (R Z5257 u63 63) u127 127),Z917,Z917⟩,⟨Z1830,(R Z6780 u68 68),Z1830,Z1830⟩,⟨(R u62 Z2783 62),Z7457,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,Z5266,Z942,Z942⟩,⟨Z1835,(R Z6787 u68 68),Z1835,Z1835⟩,⟨(R u62 Z2792 62),(R Z7474 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z286,Z4475,Z286,Z286⟩,⟨(R u71 Z1171 71),(R (R Z5586 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z6889,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R (R Z7746 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z465 u26 26),Z4926,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1391,Z5744,Z1391,Z1391⟩,⟨Z2334,Z7078,Z2334,Z2334⟩,Z3413⟩,⟨⟨Z683,(R Z5109 u84 84),Z683,Z683⟩,⟨Z1706,(R Z6411 u28 28),Z1706,Z1706⟩,⟨(R (R Z2607 u116 116) u122 122),Z7266,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4168 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z995 u28 28),(R (R Z5312 u63 63) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1897 u53 53),(R (R Z6827 u68 68) u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2850 u63 63),(R Z7591 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4570,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R Z5640 u96 96),Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u122 122),Z7772,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4979 u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5774,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z7139,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5138 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R Z6715 u68 68),Z1751,Z1751⟩,⟨Z2659,Z7300,Z2659,Z2659⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5472 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1937,(R Z6848 u68 68),Z1937,Z1937⟩,⟨(R Z2904 u64 64),(R Z7628 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4648 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z5669,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z6978,Z2173,Z2173⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7810 u104 104) u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z620,Z5006,Z620,Z620⟩,⟨(R Z1577 u63 63),(R Z5814 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7179,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3528⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1773,(R Z6739 u68 68),Z1773,Z1773⟩,⟨Z2676,Z7364,Z2676,Z2676⟩,Z3778⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4366 u63 63) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1132 7),(R Z5515 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,(R Z6868 u68 68),Z1975,Z1975⟩,⟨(R u57 Z2948 57),Z7699,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,Z4724,Z387,Z387⟩,⟨Z1369,(R (R Z5707 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u12 Z2246 12),(R Z7043 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3352⟩,⟨⟨Z651,(R (R Z5046 u63 63) u127 127),Z651,Z651⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5868 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7232,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3609⟩,⟨⟨(R u65 Z853 65),(R (R Z5234 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z6760 u68 68),Z1819,Z1819⟩,⟨(R u117 Z2755 117),Z7438,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4084,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,Z5274,Z961,Z961⟩,⟨Z1839,(R Z6806 u68 68),Z1839,Z1839⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7568 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z290,Z4496,Z290,Z290⟩,⟨Z1177,(R Z5593 u96 96),Z1177,Z1177⟩,⟨Z2036,Z6893,Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R Z7753 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4936 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5751 u63 63) u127 127),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2344 u125 125),Z7101,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3430⟩,⟨⟨Z693,(R (R Z5116 u84 84) u96 96),Z693,Z693⟩,⟨Z1726,(R Z6495 u28 28),Z1726,Z1726⟩,⟨Z2622,Z7272,Z2622,Z2622⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4184 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u53 53),(R Z5431 u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1903 117),(R Z6833 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2855 117),(R (R Z7595 u28 28) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4592 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5651 u63 63) u96 96) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2136,Z6933,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7780 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4985 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1499 u125 125),Z5780,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7147 u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3503⟩,⟨⟨(R u7 Z725 7),(R Z5145 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R (R Z6721 u28 28) u68 68),Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z7323,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4249 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,(R (R Z5487 u63 63) u127 127),Z1100,Z1100⟩,⟨Z1949,(R Z6852 u68 68),Z1949,Z1949⟩,⟨(R (R Z2927 u104 104) u116 116),Z7654,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2186 u122 122),(R Z6995 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3318,(R Z7828 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z628,(R (R Z5011 u63 63) u127 127),Z628,Z628⟩,⟨Z1591,(R (R Z5827 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u112 Z2490 112),Z7191,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3545⟩,⟨⟨(R u112 Z799 112),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1790,(R Z6744 u68 68),Z1790,Z1790⟩,⟨Z2680,(R Z7383 u104 104),Z2680,Z2680⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4392,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5529,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R (R Z6872 u68 68) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7723 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4730 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5715,Z1375,Z1375⟩,⟨(R u12 Z2258 12),(R Z7051 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3372⟩,⟨⟨Z656,(R (R Z5056 u63 63) u127 127),Z656,Z656⟩,⟨(R u1 Z1672 1),Z6029,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7246 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩,⟨⟨(R u82 Z897 82),(R Z5241 u96 96),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1823,(R Z6766 u68 68),Z1823,Z1823⟩,⟨(R u117 Z2764 117),(R Z7447 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4132 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),Z5290,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6812 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u126 Z2815 126),(R Z7578 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z294,(R (R Z4512 u63 63) u127 127),Z294,Z294⟩,⟨Z1193,(R Z5602 u96 96),Z1193,Z1193⟩,⟨(R Z2054 u48 48),Z6897,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4966 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5756 u107 107),Z1461,Z1461⟩,⟨Z2348,Z7119,Z2348,Z2348⟩,Z3445⟩,⟨⟨(R Z703 u94 94),(R Z5127 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1739,(R Z6527 u116 116),Z1739,Z1739⟩,⟨Z2632,(R Z7278 u104 104),Z2632,Z2632⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,(R (R (R Z5442 u63 63) u96 96) u127 127),Z1054,Z1054⟩,⟨Z1919,(R (R Z6840 u28 28) u68 68),Z1919,Z1919⟩,⟨(R Z2876 u127 127),Z7601,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z5655,Z1235,Z1235⟩,⟨Z2159,(R Z6941 u104 104),Z2159,Z2159⟩,⟨(R u62 Z3188 62),Z7786,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4992,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1515 62),(R (R Z5787 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2394 126),(R Z7156 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3509⟩,⟨⟨(R u71 Z740 71),(R Z5151 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R Z6725 u68 68),Z1761,Z1761⟩,⟨Z2668,(R Z7333 u28 28),Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4326,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5500,Z1105,Z1105⟩,⟨Z1957,(R (R Z6858 u68 68) u104 104),Z1957,Z1957⟩,⟨(R u57 Z2938 57),Z7674,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4692 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,Z5695,Z1355,Z1355⟩,⟨Z2198,Z7005,Z2198,Z2198⟩,⟨Z3326,(R Z7851 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z635,Z5018,Z635,Z635⟩,⟨(R (R Z1603 u96 96) u127 127),Z5854,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u112 (R Z2502 u104 104) 112),Z7198,(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,Z3574⟩,⟨⟨(R u1 Z825 1),(R Z5190 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,(R Z6751 u68 68),Z1797,Z1797⟩,⟨Z2684,(R Z7393 u116 116),Z2684,Z2684⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4423 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5548,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R (R (R Z6876 u68 68) u104 104) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7730 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4909 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1379,Z1379⟩,⟨Z2282,Z7061,Z2282,Z2282⟩,Z3378⟩,⟨⟨Z663,(R Z5067 u84 84),Z663,Z663⟩,⟨(R u65 Z1692 65),Z6071,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7253 u28 28),Z2560,Z2560⟩,Z3618⟩,⟨⟨(R u82 Z909 82),Z5247,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1827,(R Z6772 u68 68),Z1827,Z1827⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7452 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R (R Z5302 u63 63) u127 127),Z980,Z980⟩,⟨Z1871,(R Z6821 u68 68),Z1871,Z1871⟩,⟨Z2831,(R Z7586 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z298,(R (R Z4551 u63 63) u127 127),Z298,Z298⟩,⟨Z1202,(R Z5614 u96 96),Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z6909,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,(R (R Z7768 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z519,(R Z4970 u107 107),Z519,Z519⟩,⟨Z1484,Z5762,Z1484,Z1484⟩,⟨(R u62 Z2365 62),(R Z7128 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3451⟩,⟨⟨(R u7 Z710 7),(R Z5133 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z6653 u104 104),Z1744,Z1744⟩,⟨Z2655,(R (R Z7285 u104 104) u116 116),Z2655,Z2655⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4206,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1064 117),(R (R Z5453 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1930,(R (R Z6844 u28 28) u68 68),Z1930,Z1930⟩,⟨Z2888,(R Z7618 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),Z4630,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5661,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2163,(R Z6969 u116 116),Z2163,Z2163⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7798 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4997,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1554,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1554,Z1554⟩,⟨(R (R Z2425 u48 48) u63 63),Z7162,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R Z5157 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z6733 u68 68),Z1765,Z1765⟩,⟨Z2672,(R Z7356 u28 28),Z2672,Z2672⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4348,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z5509 u96 96),Z1118,Z1118⟩,⟨(R Z1971 u104 104),(R (R Z6864 u68 68) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2942 57),(R Z7688 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4706 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z5700,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2209,(R Z7032 u116 116),Z2209,Z2209⟩,Z3337⟩,⟨⟨Z646,(R (R (R Z5028 u63 63) u107 107) u127 127),Z646,Z646⟩,⟨Z1614,(R (R Z5861 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2507,Z7218,Z2507,Z2507⟩,Z3591⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5222 u96 96),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1815 u107 107),(R Z6755 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2748 117),(R Z7421 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨Z267,(R (R (R Z4467 u63 63) u96 96) u127 127),Z267,Z267⟩,⟨(R u71 Z1163 71),Z5574,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6884,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R (R Z7739 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R (R Z5731 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2310,(R Z7072 u28 28),Z2310,Z2310⟩,Z3385⟩,⟨⟨Z677,(R Z5096 u84 84),Z677,Z677⟩,⟨(R u65 Z1700 65),Z6269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u18 18),Z7259,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3642⟩,⟨⟨Z926,Z5258,Z926,Z926⟩,⟨Z1831,(R Z6782 u68 68),Z1831,Z1831⟩,⟨(R u62 Z2786 62),(R Z7459 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5267 u63 63) u127 127),Z943,Z943⟩,⟨Z1836,(R (R Z6788 u68 68) u104 104),Z1836,Z1836⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7476,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z287,(R Z4478 u107 107),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5587 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z6890,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R (R Z7749 u28 28) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4927,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1392,Z5745,Z1392,Z1392⟩,⟨Z2336,(R Z7080 u116 116),Z2336,Z2336⟩,Z3425⟩,⟨⟨Z685,(R Z5112 u84 84),Z685,Z685⟩,⟨Z1712,Z6469,Z1712,Z1712⟩,⟨Z2613,(R Z7267 u104 104),Z2613,Z2613⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4172 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z5418 u96 96),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1899,(R (R Z6829 u28 28) u68 68),Z1899,Z1899⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R Z7592 u28 28) u104 104),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4572,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6923,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7774 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4980 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5776,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z7141,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩,⟨⟨(R u7 Z720 7),(R Z5140 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z6718 u68 68),Z1752,Z1752⟩,⟨(R Z2660 u116 116),Z7301,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4218 u107 107),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1092,(R Z5475 u107 107),Z1092,Z1092⟩,⟨Z1942,(R Z6849 u68 68),Z1942,Z1942⟩,⟨Z2908,Z7637,Z2908,Z2908⟩⟩,⟨⟨Z334,Z4676,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6986,Z2177,Z2177⟩,⟨(R u126 Z3301 126),(R Z7813 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨(R Z1578 u63 63),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u112 Z2481 112),Z7182,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3530⟩,⟨⟨(R u12 Z775 12),(R Z5178 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1777,(R Z6741 u68 68),Z1777,Z1777⟩,⟨Z2677,Z7366,Z2677,Z2677⟩,Z3780⟩⟩,⟨⟨⟨Z164,(R (R Z4367 u63 63) u127 127),Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5519 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u104 104),(R (R Z6869 u68 68) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),Z7701,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4727 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5711,Z1372,Z1372⟩,⟨(R u12 Z2251 12),Z7044,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3353⟩,⟨⟨Z652,Z5049,Z652,Z652⟩,⟨Z1659,(R (R Z5872 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z7238 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩,⟨⟨(R u65 Z854 65),(R Z5235 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z6761 u68 68),Z1820,Z1820⟩,⟨(R u117 Z2757 117),(R Z7442 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4100,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R Z5276 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1842,(R (R Z6808 u28 28) u68 68),Z1842,Z1842⟩,⟨(R u126 Z2809 126),Z7569,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z291,Z4502,Z291,Z291⟩,⟨Z1182,(R Z5596 u96 96),Z1182,Z1182⟩,⟨Z2042,Z6894,Z2042,Z2042⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7754 u28 28) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z484,Z4952,Z484,Z484⟩,⟨Z1447,(R (R Z5752 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z7103,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3439⟩,⟨⟨(R Z699 u94 94),(R (R Z5121 u84 84) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,Z6497,Z1729,Z1729⟩,⟨Z2623,(R Z7273 u104 104),Z2623,Z2623⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1047 u53 53),(R Z5432 u96 96),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1905 117),(R Z6835 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2857,(R Z7596 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z321 71),(R Z4604 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u96 96),(R (R (R Z5652 u63 63) u96 96) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2147,Z6937,Z2147,Z2147⟩,⟨(R u62 Z3181 62),(R Z7782 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4989 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 Z1504 62),Z5781,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7150 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3505⟩,⟨⟨(R u71 Z733 71),(R Z5146 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z6722 u68 68),Z1758,Z1758⟩,⟨(R Z2664 u116 116),Z7325,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4251 u63 63) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1101 u18 18),Z5494,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1950,(R (R Z6854 u68 68) u116 116),Z1950,Z1950⟩,⟨(R Z2928 u104 104),Z7661,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z338 7),Z4688,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5684,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2187 u122 122),(R Z6997 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,(R Z7833 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z629,(R Z5012 u107 107),Z629,Z629⟩,⟨(R Z1600 u96 96),(R (R Z5831 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u112 Z2493 112),(R Z7192 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3546⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5184 u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,(R Z6745 u68 68),Z1791,Z1791⟩,⟨Z2681,Z7384,Z2681,Z2681⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4418 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R Z6873 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4731 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5716 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u12 Z2262 12),Z7055,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3373⟩,⟨⟨Z657,(R Z5061 u84 84),Z657,Z657⟩,⟨(R u1 Z1674 1),Z6031,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R Z7248 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5244 u96 96),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1824,(R Z6767 u68 68),Z1824,Z1824⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7449 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4135 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5291 u63 63) u127 127),Z969,Z969⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6813 u68 68) u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z7579,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z295,(R Z4518 u107 107),Z295,Z295⟩,⟨Z1195,(R Z5606 u96 96),Z1195,Z1195⟩,⟨(R Z2055 u48 48),Z6898,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7764 u28 28) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4967,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1469,(R Z5758 u107 107),Z1469,Z1469⟩,⟨(R u62 Z2354 62),Z7122,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446⟩,⟨⟨(R Z704 u94 94),(R Z5128 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1740,(R Z6533 u28 28),Z1740,Z1740⟩,⟨Z2635,Z7279,Z2635,Z2635⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5443,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R (R Z6841 u28 28) u68 68),Z1924,Z1924⟩,⟨Z2878,Z7602,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z5657,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,Z6960,Z2160,Z2160⟩,⟨(R u62 Z3191 62),(R Z7787 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4993 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 Z1516 62),(R (R Z5788 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,(R Z7158 u104 104),Z2401,Z2401⟩,Z3512⟩,⟨⟨(R u71 Z742 71),(R Z5152 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R (R Z6726 u68 68) u104 104),Z1762,Z1762⟩,⟨Z2669,Z7337,Z2669,Z2669⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1108 82),(R (R Z5502 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1960,(R Z6859 u68 68),Z1960,Z1960⟩,⟨(R u57 Z2939 57),Z7675,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4698,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨Z2200,(R Z7022 u104 104),Z2200,Z2200⟩,Z3328⟩,⟨⟨Z638,(R (R Z5020 u63 63) u127 127),Z638,Z638⟩,⟨(R (R Z1604 u96 96) u127 127),Z5855,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u112 (R Z2504 u104 104) 112),(R Z7200 u116 116),(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,Z3575⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1803,(R Z6752 u68 68),Z1803,Z1803⟩,⟨Z2685,Z7412,Z2685,Z2685⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4424 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R (R Z6879 u68 68) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7735 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4910 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5726,Z1384,Z1384⟩,⟨(R u112 Z2285 112),Z7062,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3380⟩,⟨⟨Z667,(R Z5071 u84 84),Z667,Z667⟩,⟨(R u65 Z1694 65),Z6075,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z7254 u28 28),Z2581,Z2581⟩,Z3619⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5252,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1828,(R Z6773 u68 68),Z1828,Z1828⟩,⟨(R (R u117 Z2771 117) u125 125),Z7453,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4145 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R (R Z5306 u63 63) u127 127),Z989,Z989⟩,⟨Z1893,(R Z6822 u68 68),Z1893,Z1893⟩,⟨(R (R Z2847 u53 53) u63 63),(R Z7588 u28 28),(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4554 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1203,Z1203⟩,⟨(R u57 Z2095 57),Z6911,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3116,Z7769,Z3116,Z3116⟩⟩,⟨⟨(R Z540 u76 76),Z4973,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,Z5765,Z1485,Z1485⟩,⟨(R u62 Z2367 62),(R Z7131 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3454⟩,⟨⟨(R u7 Z713 7),(R Z5135 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z6655 u104 104),Z1746,Z1746⟩,⟨Z2656,(R Z7288 u116 116),Z2656,Z2656⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4207,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1067 117),(R (R Z5463 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R (R Z6845 u28 28) u68 68),Z1931,Z1931⟩,⟨Z2897,Z7619,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4645 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5662 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2164,Z6971,Z2164,Z2164⟩,⟨(R u126 Z3201 126),Z7799,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4999,Z599,Z599⟩,⟨Z1555,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1555,Z1555⟩,⟨(R (R Z2426 u48 48) u63 63),(R (R Z7165 u104 104) u116 116),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R (R Z5159 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1766,(R Z6735 u68 68),Z1766,Z1766⟩,⟨Z2673,(R Z7358 u28 28),Z2673,Z2673⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5510 u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1972 u104 104),(R Z6865 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2943 57),(R Z7691 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4707 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R (R Z5701 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,Z7038,Z2213,Z2213⟩,Z3339⟩,⟨⟨Z647,Z5030,Z647,Z647⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5862 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z7221,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5224,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1816 u107 107),(R Z6757 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2749 117),Z7428,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3831⟩⟩,⟨⟨⟨Z268,Z4471,Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6885,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7741 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,Z4923,Z436,Z436⟩,⟨Z1388,Z5740,Z1388,Z1388⟩,⟨Z2320,Z7073,Z2320,Z2320⟩,Z3386⟩,⟨⟨Z678,(R Z5097 u84 84),Z678,Z678⟩,⟨(R u65 Z1701 65),Z6271,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u18 18),Z7261,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3644⟩,⟨⟨Z938,(R Z5259 u107 107),Z938,Z938⟩,⟨Z1832,(R (R Z6783 u28 28) u68 68),Z1832,Z1832⟩,⟨(R u62 Z2787 62),Z7468,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4052 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,(R Z5268 u107 107),Z954,Z954⟩,⟨Z1837,(R Z6789 u68 68),Z1837,Z1837⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7478,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z288,(R Z4480 u107 107),Z288,Z288⟩,⟨(R u71 Z1174 71),(R Z5588 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z6891 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z7750 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4931,Z473,Z473⟩,⟨Z1393,(R (R Z5746 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2339,Z7096,Z2339,Z2339⟩,Z3427⟩,⟨⟨Z689,(R (R (R Z5114 u63 63) u84 84) u127 127),Z689,Z689⟩,⟨Z1723,Z6471,Z1723,Z1723⟩,⟨Z2619,Z7268,Z2619,Z2619⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4179 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5421,Z1023,Z1023⟩,⟨(R u117 Z1900 117),(R Z6830 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2852 117),(R Z7593 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4586 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5646 u63 63) u96 96) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),Z6925,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7776,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4981 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5777,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z7143 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩,⟨⟨(R u7 Z722 7),(R Z5142 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,(R Z6719 u68 68),Z1753,Z1753⟩,⟨(R Z2661 u116 116),Z7320,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u18 18),(R Z5479 u107 107),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1943,(R Z6850 u68 68),Z1943,Z1943⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7646 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4682,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R (R Z5671 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u122 122),(R Z6987 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z7823 u104 104),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨Z623,Z5009,Z623,Z623⟩,⟨(R Z1579 u63 63),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u112 Z2486 112),Z7185,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3531⟩,⟨⟨(R Z782 u48 48),(R Z5180 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1787,(R Z6742 u68 68),Z1787,Z1787⟩,⟨Z2678,Z7367,Z2678,Z2678⟩,Z3782⟩⟩,⟨⟨⟨Z194,Z4376,Z194,Z194⟩,⟨(R u7 Z1137 7),(R (R (R Z5520 u63 63) u96 96) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z6870 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7703 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4728 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z5712,Z1373,Z1373⟩,⟨(R u12 Z2252 12),Z7047,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3357⟩,⟨⟨Z653,(R (R Z5050 u63 63) u127 127),Z653,Z653⟩,⟨(R u1 Z1663 1),(R (R Z6021 u68 68) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z7242,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩,⟨⟨(R u65 Z856 65),(R Z5236 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R Z6762 u68 68) u116 116),Z1821,Z1821⟩,⟨(R u117 Z2758 117),(R Z7444 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5282 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1844,(R Z6809 u68 68),Z1844,Z1844⟩,⟨(R u126 Z2812 126),Z7572,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z292,Z4506,Z292,Z292⟩,⟨Z1183,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1183,Z1183⟩,⟨(R Z2052 u48 48),Z6895,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3071,(R Z7755 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z485 90),(R Z4953 u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1458,(R Z5753 u107 107),Z1458,Z1458⟩,⟨(R Z2346 u125 125),(R Z7105 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3441⟩,⟨⟨(R Z701 u94 94),(R (R Z5125 u84 84) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1734,Z6507,Z1734,Z1734⟩,⟨Z2626,Z7274,Z2626,Z2626⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u53 53),(R Z5440 u96 96),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),(R (R Z6837 u68 68) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2863 117),Z7598,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4610 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5653,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2151,Z6939,Z2151,Z2151⟩,⟨(R u62 Z3182 62),Z7783,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1509 62),(R (R Z5782 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),(R Z7153 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3506⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,(R Z6723 u68 68),Z1759,Z1759⟩,⟨Z2665,Z7326,Z2665,Z2665⟩,Z3715⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨(R Z1102 u18 18),Z5496,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1955,(R Z6856 u68 68),Z1955,Z1955⟩,⟨(R (R Z2929 u104 104) u116 116),Z7667,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4689 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5686 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),(R (R Z6999 u28 28) u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3321,(R (R Z7844 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z631,Z5015,Z631,Z631⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5836 u63 63) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u112 Z2499 112),Z7193,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3550⟩,⟨⟨Z811,(R Z5185 u84 84),Z811,Z811⟩,⟨Z1792,(R (R Z6746 u68 68) u116 116),Z1792,Z1792⟩,⟨Z2682,Z7385,Z2682,Z2682⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4419 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5539,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R (R Z6874 u68 68) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z7728 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4732 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5719 u107 107),Z1377,Z1377⟩,⟨(R u112 Z2279 112),Z7056,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3375⟩,⟨⟨Z660,(R Z5063 u84 84),Z660,Z660⟩,⟨(R u1 Z1675 1),Z6035,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7250 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3616⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5245 u96 96),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1825,(R (R Z6769 u28 28) u68 68),Z1825,Z1825⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7450 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4136 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z5300,Z976,Z976⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6814 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z7582,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,(R (R Z4549 u63 63) u127 127),Z296,Z296⟩,⟨Z1197,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1197,Z1197⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7765 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4968,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1470,(R Z5759 u107 107),Z1470,Z1470⟩,⟨(R u62 Z2356 62),Z7124,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3447⟩,⟨⟨Z705,(R (R Z5129 u84 84) u107 107),Z705,Z705⟩,⟨Z1741,(R Z6595 u116 116),Z1741,Z1741⟩,⟨Z2651,Z7280,Z2651,Z2651⟩,Z3675⟩⟩,⟨⟨⟨Z35,Z4199,Z35,Z35⟩,⟨(R u117 Z1058 117),(R Z5445 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,(R (R Z6842 u28 28) u68 68),Z1925,Z1925⟩,⟨Z2884,(R Z7603 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5658,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,(R Z6961 u28 28),Z2161,Z2161⟩,⟨(R u62 Z3192 62),(R (R Z7789 u104 104) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4994,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 Z1520 62),(R Z5793 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2412,Z7159,Z2412,Z2412⟩,Z3515⟩,⟨⟨(R u71 Z745 71),(R Z5155 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z6728 u68 68),Z1763,Z1763⟩,⟨Z2670,Z7339,Z2670,Z2670⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1114 82),(R (R Z5507 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1968,(R (R Z6861 u68 68) u116 116),Z1968,Z1968⟩,⟨(R u57 Z2940 57),(R Z7676 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4700,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,(R (R Z5697 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2206,Z7023,Z2206,Z2206⟩,Z3333⟩,⟨⟨Z641,(R Z5021 u107 107),Z641,Z641⟩,⟨(R Z1605 u127 127),(R (R Z5856 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u112 (R Z2505 u104 104) 112),Z7216,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,Z3579⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1813 u107 107),(R Z6753 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2686,(R Z7413 u28 28),Z2686,Z2686⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4440 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R (R Z6881 u68 68) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7736 u28 28) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4911 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,Z5729,Z1385,Z1385⟩,⟨(R (R Z2292 u76 76) u107 107),Z7069,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3382⟩,⟨⟨Z675,(R (R (R Z5072 u63 63) u84 84) u127 127),Z675,Z675⟩,⟨(R u65 Z1695 65),Z6087,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2582 u18 18),(R (R Z7255 u28 28) u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3620⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5255,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1829,(R Z6776 u68 68),Z1829,Z1829⟩,⟨Z2772,Z7455,Z2772,Z2772⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4151 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u18 18) u28 28),Z5310,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R Z1894 u53 53),(R Z6823 u68 68),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2848 u53 53),(R Z7589 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z306 7),Z4566,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1205,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z1205,Z1205⟩,⟨(R u121 Z2115 121),(R Z6912 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7770,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4977,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,Z5766,Z1487,Z1487⟩,⟨(R u62 Z2368 62),(R Z7133 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3456⟩,⟨⟨(R u7 Z714 7),(R Z5136 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,(R Z6713 u68 68),Z1749,Z1749⟩,⟨Z2657,Z7294,Z2657,Z2657⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R Z5464 u107 107),Z1070,Z1070⟩,⟨Z1935,(R (R (R Z6846 u28 28) u68 68) u116 116),Z1935,Z1935⟩,⟨(R Z2899 u64 64),Z7620,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4646 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),Z5666,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z6974,Z2166,Z2166⟩,⟨(R u126 Z3202 126),(R Z7801 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,Z5000,Z609,Z609⟩,⟨Z1558,(R Z5809 u107 107),Z1558,Z1558⟩,⟨(R u112 Z2429 112),(R Z7168 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3522⟩,⟨⟨(R u71 Z751 71),(R (R Z5163 u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,(R Z6737 u68 68),Z1768,Z1768⟩,⟨Z2674,(R (R Z7360 u28 28) u116 116),Z2674,Z2674⟩,Z3775⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4358,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1126 u94 94),(R Z5511 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1973 u104 104),(R Z6866 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2945 57),(R Z7693 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4708 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1366 u28 28),Z5705,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,Z7040,Z2242,Z2242⟩,Z3341⟩,⟨⟨Z649,Z5033,Z649,Z649⟩,⟨(R (R Z1629 u28 28) u64 64),Z5866,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),Z7223,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3606⟩,⟨⟨(R u65 Z849 65),Z5225,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z6758 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2751 117),(R Z7434 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩,⟨⟨⟨Z269,Z4472,Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z6886,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7743 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4924 u96 96),Z440,Z440⟩,⟨Z1389,Z5741,Z1389,Z1389⟩,⟨Z2325,Z7075,Z2325,Z2325⟩,Z3388⟩,⟨⟨Z679,(R (R (R Z5101 u63 63) u84 84) u127 127),Z679,Z679⟩,⟨(R u65 Z1703 65),Z6325,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u82 Z2596 82),Z7262,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3645⟩,⟨⟨Z940,Z5262,Z940,Z940⟩,⟨Z1833,(R Z6784 u68 68),Z1833,Z1833⟩,⟨(R u62 Z2789 62),(R Z7469 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29253 ok29253)
