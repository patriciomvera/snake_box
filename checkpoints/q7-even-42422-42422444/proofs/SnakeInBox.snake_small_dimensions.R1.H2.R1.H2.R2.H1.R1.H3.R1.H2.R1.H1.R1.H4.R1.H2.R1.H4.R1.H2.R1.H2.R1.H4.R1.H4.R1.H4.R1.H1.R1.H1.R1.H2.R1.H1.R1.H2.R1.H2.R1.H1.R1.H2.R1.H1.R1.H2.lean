import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27654 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486340029205837201436) (lf 155653) (lf 155653)) (node (lf 101717107957927) (lf 1035953265466703936) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1130525565549002822) (lf 66526963769429) (lf 66526963769429)) (node (lf 892989) (lf 8560172038198548529174) (lf 892989) (lf 892989))) (node (node (lf 14161240211) (lf 7822257251347178405932) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 9150593979034708475980) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 101166075904008) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 891803990382477350) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 136350985551916) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 9150612004428334268512) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 909804095509004300) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 8781587032269226901566) (lf 3375461) (lf 3375461))) (node (node (lf 90068884478223274941366282) (lf 918836585679126586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958091) (lf 1130514567211335702) (lf 1958091) (lf 1958091)) (node (lf 1957999) (lf 765696601867108372) (lf 1957999) (lf 1957999)) (lf 102261695397895))) (node (node (node (lf 1409392645) (lf 900805693153017884) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 8043735289215570313288) (lf 1531963) (lf 1531963)) (node (lf 136354006204616) (lf 720652908340805640) (lf 136354006204616) (lf 136354006204616)) (node (lf 210014103650366) (lf 7969759136447480545306) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972877321) (lf 1035922479140831276) (lf 5972877321) (lf 5972877321)) (node (lf 117111478853827) (lf 8412697198885266473044) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025113761) (lf 107756703318024) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 8560262118987189125158) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 1026920777310011446) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249747652) (lf 138002266234954) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143297191) (lf 7231817308207136849932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 8560262136579375169606) (lf 3285391) (lf 3285391))) (node (node (lf 90673421238059478307651596) (lf 123157785346106) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 1130514567882424352) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 12348424212) (lf 2023651) (lf 2023651)) (lf 13422362631))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 4362575931) (lf 1008916274808094792) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029609626) (lf 107756703088648) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 972878685319921696) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 918828889097732140) (lf 120407060603027) (lf 120407060603027)) (node (lf 7822338331541218279556) (lf 1008926169741606998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 1044939574134423560) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 972885277557686320) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565667) (lf 1008906378532274230) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 138002668584968) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032805) (lf 7231889365801174908940) (lf 8121032805) (lf 8121032805)) (lf 3375485)) (node (node (lf 4228243495) (lf 1117002666804314176) (lf 4228243495) (lf 4228243495)) (node (lf 51132995510293) (lf 138000118186026) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 999907975236206612) (lf 8121147479) (lf 8121147479)) (lf 15301640199))) (node (node (node (lf 5435957261) (lf 9150593952646429409308) (lf 5435957261) (lf 5435957261)) (node (lf 12819316918) (lf 116561923440716) (lf 12819316918) (lf 12819316918)) (node (lf 14832853197) (lf 1044917583901540360) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 8265123224305089069100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 136347495776342) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 1071971067906097160) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 1044957171689521246) (lf 3359067) (lf 3359067))) (node (node (lf 3288653861) (lf 12214681654) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323589) (lf 137999044263956) (lf 130306155323589) (lf 130306155323589)) (node (lf 58830516477995) (lf 7453376395475658784780) (lf 58830516477995) (lf 58830516477995)) (lf 85766202163211)) (node (node (lf 12282388627) (lf 1117009263874179136) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 138004682096688) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299993) (lf 855766396733620246) (lf 141303956299993) (lf 141303956299993)) (lf 9150359765465805717532)))) (node (node (node (node (lf 548899) (lf 900805692213428252) (lf 548899) (lf 548899)) (node (lf 101717107859607) (lf 15435874368) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 1130525565817438282) (lf 8120901717) (lf 8120901717)) (node (lf 2056429) (lf 7674755344256643710998) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 8412553061706957799468) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 126457528238156) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 972867685371379720) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 972878685722574886) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 8264979114614571089974) (lf 4362346525) (lf 4362346525)) (node (lf 99135754527523827993837576) (lf 136354475212896) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108203214782563847118798918) (lf 1044912086343385100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506533) (lf 8560289153779092930622) (lf 3506533) (lf 3506533))) (node (node (lf 11544125602) (lf 8265096210403906191418) (lf 11544125602) (lf 11544125602)) (node (lf 1071978771065159878) (lf 1130494776270176282) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958118) (lf 909811792090447892) (lf 1958118) (lf 1958118)) (lf 116553870213131))) (node (node (node (lf 13221798021) (lf 918820091662532636) (lf 13221798021) (lf 13221798021)) (node (lf 32439015923739) (lf 116561655005256) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 76969035268104) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 8560262112390119358490) (lf 3195139) (lf 3195139))) (node (node (lf 5972959241) (lf 7527172396562072010796) (lf 5972959241) (lf 5972959241)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709890896033) (lf 104465953177608) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 7969903260431649685546) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 1116992771199598646) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 137998775795720) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 8781343810401557757964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391859) (lf 8781623067663315697738) (lf 3391859) (lf 3391859))) (node (node (lf 130303739125925) (lf 1035930175990972474) (lf 130303739125925) (lf 130303739125925)) (node (lf 102157552558725185994768402) (lf 1130514568150859812) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056403) (lf 104465953177620) (lf 2056403) (lf 2056403)) (lf 13690830855))) (node (node (node (lf 95118293049477) (lf 85769021210652) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575901) (lf 125357748158536) (lf 4362575901) (lf 4362575901)) (node (lf 6241869909) (lf 122052099080200) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 7969849211738563002400) (lf 3293455) (lf 3293455))) (node (node (lf 119857237680274) (lf 8043735273822407524396) (lf 119857237680274) (lf 119857237680274)) (node (lf 8412670172896167501956) (lf 14630469718) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181492323) (lf 936856480001851400) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 1044953867785797680) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 1116992771199778870) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 138004682096648) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659657) (lf 7969759128750899150860) (lf 128108608659657) (lf 128108608659657)) (lf 3473789)) (node (node (lf 4362477613) (lf 1008918473160097856) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400518164) (lf 1130514568553513002) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974903) (lf 1071978764487606292) (lf 974903) (lf 974903)) (lf 16643981323))) (node (node (node (lf 3288604689) (lf 136349911810076) (lf 3288604689) (lf 3288604689)) (node (lf 1441187619047702560) (lf 1026932871938097228) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101304989) (lf 747685501624123400) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 101166076002340) (lf 3490077) (lf 3490077))) (node (node (lf 87971467575436) (lf 9150566939844758159404) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933703852103) (lf 1008926170412744794) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497681061) (lf 1044957166320730120) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490139) (lf 7969876249829001691198) (lf 3490139) (lf 3490139))) (node (node (lf 7046832167) (lf 954865381221597242) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898132676) (lf 16844718100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355938164155175485482) (lf 8191264172823892541452) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 819749693805658123)) (node (node (lf 12349489316) (lf 7114244160) (lf 12349489316) (lf 12349489316)) (node (lf 1777753) (lf 138003608961118) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 855785094336987158) (lf 141303956185273) (lf 141303956185273)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597573) (lf 981870486714056732) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 16643981376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 1071971068376105040) (lf 8120901705) (lf 8120901705)) (node (lf 1941725) (lf 8560262110191096102934) (lf 1941725) (lf 1941725))) (node (node (lf 12215050386) (lf 9150422824656682041388) (lf 12215050386) (lf 12215050386)) (node (lf 46734412161093) (lf 981901273039814740) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 855775192826560520) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391803) (lf 8560145025396877279270) (lf 3391803) (lf 3391803))) (node (node (lf 6509830161) (lf 102266795671606) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147973) (lf 136354743648356) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643271) (lf 7453160222693544607756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424615) (lf 8560181070686570725444) (lf 3424615) (lf 3424615))) (node (node (lf 1417261) (lf 1008908577555529786) (lf 1417261) (lf 1417261)) (node (lf 1513254010118275088) (lf 1130507970409906202) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974947) (lf 891800691847462932) (lf 974947) (lf 974947)) (lf 125351036977163))) (node (node (node (lf 581639) (lf 918820093004709916) (lf 581639) (lf 581639)) (node (lf 11584825526706189451290) (lf 1026930672914841672) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625000986) (lf 1044912086343319560) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3350935) (lf 7453250305681208459296) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323008520) (lf 900814490588217388) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 125908377215173) (lf 9150593983432754987092) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345375905) (lf 118759604551688) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211591) (lf 111063023042608) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 8265060179407863906358) (lf 12013854883) (lf 12013854883)) (node (lf 12175328511995280900106) (lf 137999849668616) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 7453205258689818394636) (lf 1908841) (lf 1908841)) (node (lf 3408249) (lf 8781695128555888640080) (lf 3408249) (lf 3408249))) (node (node (lf 129753983303820) (lf 918844280247222336) (lf 129753983303820) (lf 129753983303820)) (node (lf 14698569923) (lf 1130496976098770982) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 999903577189629972) (lf 1728691) (lf 1728691)) (lf 7114244107))) (node (node (node (lf 94568470126724) (lf 8412697168098940895260) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362592315) (lf 13422641224) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 82466593488904) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 7674737335355692335136) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 954857686116761644) (lf 1286173) (lf 1286173)) (node (lf 12027736542807803314182) (lf 15033172054) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007363) (lf 972886377069330440) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 936856486981271620) (lf 3424597) (lf 3424597))) (node (node (lf 6912663591) (lf 8412724203990356328502) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939109294114947084) (lf 1130496974353940492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 909804095509233676) (lf 128108541542600) (lf 128108541542600)) (lf 3383707)) (node (node (lf 3959873587) (lf 1117004865827602496) (lf 3959873587) (lf 3959873587)) (node (lf 120960776315090) (lf 104461456883760) (lf 120960776315090) (lf 120960776315090)) (node (lf 16712130791) (lf 7010483406417541988374) (lf 16712130791) (lf 16712130791)) (lf 7527046286976412385308))) (node (node (node (lf 1812111379) (lf 8043600165833586163756) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 8265123241897275113548) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 882793492458504200) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1044925280483147812) (lf 3309863) (lf 3309863))) (node (node (lf 120957017759884) (lf 123156845821996) (lf 120957017759884) (lf 120957017759884)) (node (lf 48933166964745) (lf 1026940568922259546) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474179749) (lf 738667307118788620) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277151) (lf 7969885257028256448574) (lf 3277151) (lf 3277151))) (node (node (lf 7046733833) (lf 1026922976333267002) (lf 7046733833) (lf 7046733833)) (node (lf 8707854107422429315212) (lf 138002668584980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742765) (lf 720658405899026452) (lf 7315742765) (lf 7315742765)) (lf 981879282806915083)) (node (node (lf 1499191) (lf 1026940568519524416) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130517868430622782) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315186360) (lf 7305766419586253045782) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 100066027552796)))) (node (node (node (node (lf 106663500726404) (lf 85769021030428) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653869361651826838) (lf 918844282260521032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 1130531064717836382) (lf 136904298930377) (lf 136904298930377)) (node (lf 7449862207) (lf 7231889373497756303386) (lf 7449862207) (lf 7449862207))) (node (node (lf 1543675913) (lf 94563771875372) (lf 1543675913) (lf 1543675913)) (node (lf 55531042021381) (lf 116555346788436) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025179345) (lf 972868784883023880) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 7969876236634862157862) (lf 3277119) (lf 3277119))) (node (node (lf 15033704604) (lf 954863182198341686) (lf 15033704604) (lf 15033704604)) (node (lf 128107132035269) (lf 137998105485324) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608413863) (lf 6272586616372495335436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441003) (lf 7969930297422576746566) (lf 3441003) (lf 3441003))) (node (node (lf 24741897609229) (lf 8486484160886587736122) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 1130525562596212762) (lf 15101206733) (lf 15101206733)) (node (lf 811059) (lf 101166210138132) (lf 811059) (lf 811059)) (lf 136347495432203))) (node (node (node (lf 106507) (lf 8043735265026314502172) (lf 106507) (lf 106507)) (node (lf 1126004372998078634) (lf 8265123239698251857992) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610379350171) (lf 91262015406088) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 855785095008075808) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 918828887755554860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 126458065109076) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005126304) (lf 891817184522125320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457353) (lf 972881979022753840) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 8265096208204882935862) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 138001460477960) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755017) (lf 7453232280287582666764) (lf 66527500755017) (lf 66527500755017)) (lf 3506553)) (node (node (lf 4228259887) (lf 1008916274136809536) (lf 4228259887) (lf 4228259887)) (node (lf 51132995625029) (lf 1130514568285077542) (lf 51132995625029) (lf 51132995625029)) (node (lf 958549) (lf 936856480001851412) (lf 958549) (lf 958549)) (lf 119853881704459))) (node (node (node (lf 918828892453707908) (lf 8412724189696705167388) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 96111964126363120197550110) (lf 8043735291414593568844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241755165) (lf 891795194289242120) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 8191327234213792120864) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1026915279752052780) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007083520195) (lf 1117018059967332438) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930162520133) (lf 936859778536783880) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359063) (lf 1044943977549987910) (lf 3359063) (lf 3359063))) (node (node (lf 15436406946) (lf 1026920777712959542) (lf 15436406946) (lf 15436406946)) (node (lf 130305886871749) (lf 1130514566540247052) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030211084331) (lf 1044936278015803404) (lf 61030211084331) (lf 61030211084331)) (lf 3506559)) (node (node (lf 1466531) (lf 1026937269984591936) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 138002265882672) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 7969741119849947774998) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 8264916049926136627228))) (node (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 5570617411) (lf 9150566957436944203852) (lf 5570617411) (lf 5570617411)) (node (lf 6376087639) (lf 999887084514967560) (lf 6376087639) (lf 6376087639)) (node (lf 3326251) (lf 8781505953182282924068) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 14630600794) (lf 44535120437257) (lf 44535120437257)) (node (lf 1044961022799544484) (lf 101164465160204) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440993) (lf 8781560010671462629438) (lf 3440993) (lf 3440993))) (node (node (lf 58827831877675) (lf 1116994970222854202) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827025) (lf 1130496975025029142) (lf 1827025) (lf 1827025)) (node (lf 15906676941) (lf 882787994900283412) (lf 15906676941) (lf 15906676941)) (lf 981884780365135883)) (node (node (lf 11437512784544503578646) (lf 1026943867054456896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 1130525565414785092) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056411) (lf 7305793441184017317910) (lf 2056411) (lf 2056411)) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 286725) (lf 837755299711893532) (lf 286725) (lf 286725)) (node (lf 105015777091751) (lf 15301640256) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1130534361642156102) (lf 6510288981) (lf 6510288981)) (node (lf 761917) (lf 7674737329858134196246) (lf 761917) (lf 761917))) (node (node (lf 945853788618670227) (lf 837764094462738476) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 13624729795) (lf 1026932872340865100) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051105) (lf 855774093314916360) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 972868784883105830) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 7379535399074901999670) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 126458870415456) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 936825693675880460) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 8191327250706466537534) (lf 3391845) (lf 3391845))) (node (node (lf 90068884532267570048622602) (lf 112162668904506) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827015) (lf 1130517865746268182) (lf 1827015) (lf 1827015)) (node (lf 7449960551) (lf 101165404733460) (lf 7449960551) (lf 7449960551)) (lf 12482723851))) (node (node (node (lf 4630814725) (lf 8265042150715703230492) (lf 4630814725) (lf 4630814725)) (node (lf 34638710399003) (lf 8265096218100487585864) (lf 34638710399003) (lf 34638710399003)) (node (lf 136354476007624) (lf 738667307118723080) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249018081) (lf 1044936278955327514) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214764553) (lf 94565114052652) (lf 2214764553) (lf 2214764553)) (node (lf 125907571876035) (lf 8486484175180238897236) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490593) (lf 108856349163528) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 101166478655530) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 1035927976698970166) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874296258756) (lf 138003608412254) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 135805189808295) (lf 7305604284502109274124) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342703) (lf 8781623065464292442182) (lf 3342703) (lf 3342703))) (node (node (lf 90673421238057828838834188) (lf 9150593969139103825978) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 1130517866417356832) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 104457765781524) (lf 2023635) (lf 2023635)) (lf 13422362635))) (node (node (node (lf 42334217805837) (lf 981870486714236956) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124077) (lf 123158724870216) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 108856348934152) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 999900283084193824) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 112161729380396) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412634141899923931268) (lf 1026940568519524438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181475939) (lf 1071961172301299720) (lf 7181475939) (lf 7181475939)) (node (lf 3539277) (lf 972886377069330480) (lf 3539277) (lf 3539277))) (node (node (lf 15369281699) (lf 1026920777310191670) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140427) (lf 138003205521416) (lf 51132727140427) (lf 51132727140427)) (node (lf 7047258185) (lf 7305676342096147333132) (lf 7047258185) (lf 7047258185)) (lf 3391869)) (node (node (lf 7449468967) (lf 954875276826345536) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 138001058709546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 936859778536783892) (lf 8121147447) (lf 8121147447)) (lf 15301640203))) (node (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (node (lf 35738356260897) (lf 9150539935839179931724) (lf 35738356260897) (lf 35738356260897)) (node (lf 14832853149) (lf 720660604922314760) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 7969741127546529169444) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663780156267462668) (lf 8412697176895033917484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 16643981398) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304034852) (lf 999917870841004040) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391835) (lf 1071984267011932264) (lf 3391835) (lf 3391835))) (node (node (lf 2617548809) (lf 136351656640566) (lf 2617548809) (lf 2617548809)) (node (lf 114912724033677) (lf 137999446966292) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164705535475786) (lf 7969885229540465754124) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 918820090991050763)) (node (node (lf 12550824099) (lf 119852807929920) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 104465953628222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299961) (lf 891795194289455126) (lf 141303956299961) (lf 141303956299961)) (lf 6863008536317934354460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820090991345692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669479) (lf 1117019159478976576) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 1130534361910591562) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056413) (lf 7969930271034297679894) (lf 2056413) (lf 2056413))) (node (node (lf 5838921751) (lf 8486340038001930223660) (lf 5838921751) (lf 5838921751)) (node (lf 15235375299) (lf 13691076684) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 1044925280483049480) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473719) (lf 1044936279760633894) (lf 3473719) (lf 3473719))) (node (node (lf 6509830173) (lf 8412553067204515938358) (lf 6509830173) (lf 6509830173)) (node (lf 99135754527527676485861384) (lf 126459138850916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798886) (lf 1071933684510261260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539301) (lf 8781695118660283990078) (lf 3539301) (lf 3539301))) (node (node (lf 12483657899) (lf 954865382698156090) (lf 12483657899) (lf 12483657899)) (node (lf 1712209) (lf 1130496975293464602) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 87964151709716) (lf 958563) (lf 958563)) (lf 5771886603))) (node (node (node (lf 73735) (lf 8043699236229295472668) (lf 73735) (lf 73735)) (node (lf 11584834534455804051498) (lf 9150539933640156676168) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909840411) (lf 882782497342062600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 747685502295261216) (lf 3252619) (lf 3252619))) (node (node (lf 1261056276323024916) (lf 7822320301741961707564) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 117111747322053) (lf 8486511196778003169364) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441489) (lf 107764488110088) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 8560262121186212380714) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 8412616117599299239990) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 137999044263944) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 828750301761896460) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424627) (lf 8560262142076933308496) (lf 3424627) (lf 3424627))) (node (node (lf 130303739125901) (lf 126456320278586) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 1130517866685792292) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 118759604551700) (lf 2056371) (lf 2056371)) (lf 13690830859))) (node (node (node (lf 112710479093893) (lf 10469687324) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094009373) (lf 9150611991234194735176) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 127550328307720) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 8191210140623480274976) (lf 3326223) (lf 3326223))) (node (node (lf 119859250954395) (lf 8265096202707324796972) (lf 119859250954395) (lf 119859250954395)) (node (lf 1630279) (lf 1117012562409111638) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 972885277557686280) (lf 15504023779) (lf 15504023779)) (node (lf 3342675) (lf 1071975465952673840) (lf 3342675) (lf 3342675))) (node (node (lf 15369281669) (lf 8265123229802647207990) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 137998104690700) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 8191120057635816423436) (lf 136904835915977) (lf 136904835915977)) (lf 3506557)) (node (node (lf 4362477585) (lf 1035940071326974016) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530437) (lf 1130517867088445482) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 6272586621870053474326) (lf 7986798679) (lf 7986798679)) (lf 6862963500321660567580))) (node (node (node (lf 5436088337) (lf 6863008545114027376684) (lf 5436088337) (lf 5436088337)) (node (lf 1441187619047604256) (lf 112157300277324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832804045) (lf 87964151709704) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 855774093315014692) (lf 3522845) (lf 3522845))) (node (node (lf 120957017759898) (lf 8412724198492798189612) (lf 120957017759898) (lf 120957017759898)) (node (lf 57729796874311) (lf 123159932829786) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909316706469) (lf 1071978764487606280) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 8560172060188781084734) (lf 3539291) (lf 3539291))) (node (node (lf 7046750217) (lf 102260353269818) (lf 7046750217) (lf 7046750217)) (node (lf 8117504253868195217548) (lf 138001460477972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 8781559983183671934988) (lf 1941613) (lf 1941613)) (lf 900814488306286603)) (node (node (lf 1507506) (lf 704576) (lf 1507506) (lf 1507506)) (node (lf 53332287348821) (lf 138004280049768) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956054201) (lf 972878684648833046) (lf 141303956054201) (lf 141303956054201)) (lf 8043600157037493141532)))) (node (node (node (node (lf 1335443) (lf 1008892084880932892) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925158) (lf 7822338331533634011208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 1130534362313244752) (lf 123709622493385) (lf 123709622493385)) (node (lf 140754267504860) (lf 828750302701420570) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1491095) (lf 900814488306450476) (lf 1491095) (lf 1491095)) (node (lf 55530505183301) (lf 1008922871206690900) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 882796790993436680) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473723) (lf 8781505954281794551846) (lf 3473723) (lf 3473723))) (node (node (lf 6510092321) (lf 9150422830154240180278) (lf 6510092321) (lf 6510092321)) (node (lf 119311039013063) (lf 15435907174) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608643239) (lf 7674521151578461880332) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 7969930296323065118788) (lf 3457383) (lf 3457383))) (node (node (lf 26941055131685) (lf 1026922976333447226) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256791060496) (lf 1130512368456482842) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 974931) (lf 972865486348091412) (lf 974931) (lf 974931)) (lf 7114063883))) (node (node (node (lf 73733) (lf 112160655638556) (lf 73733) (lf 73733)) (node (lf 105015911276699) (lf 109958277021768) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955624935450) (lf 82464848642056) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3449251) (lf 855771894291759136) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 1026937270387376212) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191888) (lf 122058139484168) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227975) (lf 118759604551728) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 8412634131997808754742) (lf 15235080355) (lf 15235080355)) (node (lf 12175328519691929477130) (lf 138000118136840) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 66527500755045) (lf 7453223273088327909388) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424633) (lf 8560289168072744091736) (lf 3424633) (lf 3424633))) (node (node (lf 1062944631225090188) (lf 954873077803057216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 137999849750566) (lf 14698569875) (lf 14698569875)) (node (lf 1126035161941164210) (lf 1044939574134423572) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 704523))) (node (node (node (lf 112160656171140) (lf 981870487788011548) (lf 112160656171140) (lf 112160656171140)) (node (lf 4362592311) (lf 1117002666804592712) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 101165136265224) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 7969885240535582031904) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736550504451858438) (lf 1117015860944044118) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15504007331) (lf 999907975236206600) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 1044942878038360132) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120685952352403462) (lf 123157516910646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 76973666074636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425608) (lf 936825693676109836) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408255)) (node (node (lf 3959840787) (lf 116554004594752) (lf 3959840787) (lf 3959840787)) (node (lf 118761551708356) (lf 138001460478000) (lf 118761551708356) (lf 118761551708356)) (node (lf 16712130743) (lf 7969714098252183502870) (lf 16712130743) (lf 16712130743)) (lf 7822194192156302082076))) (node (node (node (lf 1812127763) (lf 8264961094718503436332) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 8412697194487219961932) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 891800691847462920) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424553) (lf 855785095276511268) (lf 3424553) (lf 3424553))) (node (node (lf 2214846491) (lf 9150593961442522431532) (lf 2214846491) (lf 2214846491)) (node (lf 57729259986953) (lf 125358956118106) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497435301) (lf 747674506507747340) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 8191246185913173721150) (lf 3318163) (lf 3318163))) (node (node (lf 7046832137) (lf 1035930175722225722) (lf 7046832137) (lf 7046832137)) (node (lf 8707854109071898083468) (lf 138004682096660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 82466593488916) (lf 7315693645) (lf 7315693645)) (lf 1008900880973791243)) (node (node (lf 34638307581975) (lf 119853881704512) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1130525565012131902) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315055288) (lf 7969849206241004863510) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9150404801462079504412)))) (node (node (node (node (lf 872488965) (lf 10469507100) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454554312) (lf 1130534363252768862) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 210014640652382) (lf 7305676349792728727578) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5972877333) (lf 981879282807078956) (lf 5972877333) (lf 5972877333)) (node (lf 97926681079912863791333380) (lf 14227783764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490649) (lf 1044926379994693640) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309887) (lf 7969885243834116915238) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 100061330014262) (lf 1335331) (lf 1335331)) (node (lf 128107668906181) (lf 137999716098084) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407143526567) (lf 693631311650439180) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 8191291226307494019142) (lf 3457387) (lf 3457387))) (node (node (lf 26941055082509) (lf 981886980462428218) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 1130534358689366042) (lf 15101206729) (lf 15101206729)) (node (lf 679987) (lf 972868784883023892) (lf 679987) (lf 679987)) (lf 918844280247222283))) (node (node (node (lf 221195) (lf 8265096193911231774748) (lf 221195) (lf 221195)) (node (lf 1126004372998078618) (lf 981894677043822664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245001371) (lf 3221389320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 882806692772347936) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 8043699245025388494892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 14227947604) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397715736690848) (lf 936853181466918920) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3490121) (lf 1044939574134423600) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 8412670160794827784246) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 138001863180296) (lf 14698504387) (lf 14698504387)) (node (lf 8121032807) (lf 7969741114352389636108) (lf 8121032807) (lf 8121032807)) (lf 3539321)) (node (node (lf 7449485359) (lf 1026930672914726976) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 1130517866820010022) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 972885277557686292) (lf 2023543) (lf 2023543)) (lf 14630469643))) (node (node (node (lf 9961448981879765155846) (lf 8486511165991677591580) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12819316918) (lf 8265096220299510841420) (lf 12819316918) (lf 12819316918)) (node (lf 105180088500219139439820828) (lf 936831191234035720) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244315) (lf 8560262115688654241824) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 94565114232876) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503794375) (lf 15435874390) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280644) (lf 972891874627551240) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408215) (lf 1044946176573243466) (lf 3408215) (lf 3408215))) (node (node (lf 126456052375714) (lf 125356540198966) (lf 126456052375714) (lf 126456052375714)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564976683) (lf 7453340366678639755276) (lf 59930564976683) (lf 59930564976683)) (lf 3539327)) (node (node (lf 1466515) (lf 1035944469373550656) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 138002668585008) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583272) (lf 8191102048734865047574) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 8412490002516081475612))) (node (node (node (lf 12013723795) (lf 9150404810258172526636) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 8412724216084984234060) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756520478) (lf 1044923081459761160) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3391789) (lf 7305793448880598712356) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 1117012562409242714) (lf 57730333745221) (lf 57730333745221)) (node (lf 1062975421309026468) (lf 855760899175251980) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490145) (lf 7969930293024530235454) (lf 3490145) (lf 3490145))) (node (node (lf 58827831894059) (lf 109963645616186) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958097) (lf 137998776008726) (lf 1958097) (lf 1958097)) (node (lf 15906676909) (lf 891795194289242132) (lf 15906676909) (lf 15906676909)) (lf 12214255627)) (node (node (lf 11437512780695877238806) (lf 1035951066443415616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401673) (lf 1130534361507938372) (lf 5973401673) (lf 5973401673)) (node (lf 2056379) (lf 7453367393773962166294) (lf 2056379) (lf 2056379)) (lf 837755298369716252))))) (node (node (node (node (node (lf 286739) (lf 102265050841116) (lf 286739) (lf 286739)) (node (lf 105015777091735) (lf 1117018059967332416) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1130517869235929162) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711431637323710524) (lf 7969885235038023893014) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5704491029) (lf 8043618180232095678508) (lf 5704491029) (lf 5704491029)) (node (lf 14161600707) (lf 125358016593996) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 882795691481792520) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 1044926379994775590) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 7822257256844736544822) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 15033253984) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 972854491231715340) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 8560262132181328658494) (lf 3424613) (lf 3424613))) (node (node (lf 90068884532267569981440010) (lf 9150503897146556252218) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958087) (lf 1130525562327777302) (lf 1958087) (lf 1958087)) (node (lf 7449960495) (lf 882790193923571732) (lf 7449960495) (lf 7449960495)) (lf 109955995140107))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (node (lf 33539064422427) (lf 8486457146985404858440) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 747674506507681800) (lf 1794139) (lf 1794139)) (node (lf 17249009888) (lf 7674755346455666966554) (lf 17249009888) (lf 17249009888))) (node (node (lf 5972959253) (lf 11543248940) (lf 5972959253) (lf 5972959253)) (node (lf 117111747289283) (lf 981901274113589332) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961617) (lf 118753161773064) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473729) (lf 972870983906361386) (lf 3473729) (lf 3473729))) (node (node (lf 6644129827) (lf 100062672191542) (lf 6644129827) (lf 6644129827)) (node (lf 1044953874766045382) (lf 137998104625160) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870068535266394310) (lf 7453178237092054122508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3482023) (lf 8560289158177139441734) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307602444) (lf 125356808634426) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 1130494776941264932) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 118753161773076) (lf 2023603) (lf 2023603)) (lf 981896874993221643))) (node (node (node (lf 80999653353768227677749252) (lf 1008892084881113116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094124061) (lf 9150593976835685220424) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 114354578161672) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 1044936279357980704) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 9150503889449974857772) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670170696942895236) (lf 1035947767908483158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806339) (lf 891820483057057800) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 1044943972181000240) (lf 3178833) (lf 3178833))) (node (node (lf 11611185285) (lf 100062672371766) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 138003608223752) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032777) (lf 7453250294686092181516) (lf 8121032777) (lf 8121032777)) (lf 3416479)) (node (node (lf 7449600047) (lf 112155958018112) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 1130507971483648042) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 1044949469739221012) (lf 974951) (lf 974951)) (lf 15435874315))) (node (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (node (lf 35738356162593) (lf 981896874993303628) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 765696601867108360) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 981879283881033772) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259987013) (lf 8412724223781565628506) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425541) (lf 1044953867785797640) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440987) (lf 7305793463174249873470) (lf 3440987) (lf 3440987))) (node (node (lf 7046750245) (lf 900822184887844922) (lf 7046750245) (lf 7046750245)) (node (lf 130306155323533) (lf 137999849668628) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164705535475754) (lf 7674755338759085572108) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 981870486713761803)) (node (node (lf 12550824083) (lf 123151745466432) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 138001998348358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 972859988790083606) (lf 136905775456441) (lf 136905775456441)) (lf 819740898383806492)))) (node (node (node (node (lf 1204357) (lf 954848888547180572) (lf 1204357) (lf 1204357)) (node (lf 135802102669463) (lf 868416) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 1130525566220091472) (lf 6510288969) (lf 6510288969)) (node (lf 2105581) (lf 8560226081394077073430) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546408279781031942) (lf 837764095804915756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 1117004865827848268) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 91262686642184) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 7305766428382346068006) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293661) (lf 8486340043499488362550) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 15301689444) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214755541699262988326) (lf 6272568601973985820684) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359079) (lf 7674737355146901635140) (lf 3359079) (lf 3359079))) (node (node (lf 102266125508770) (lf 116560715481146) (lf 102266125508770) (lf 102266125508770)) (node (lf 53331750395977) (lf 137999044444186) (lf 53331750395977) (lf 53331750395977)) (node (lf 958547) (lf 101165807435796) (lf 958547) (lf 958547)) (lf 119852807749643))) (node (node (node (lf 188423) (lf 8265060165114212745244) (lf 188423) (lf 188423)) (node (lf 11584834534455804051482) (lf 981894675970048072) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 50033349713947) (lf 909804095508938760) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275651919880) (lf 8043681230626878980140) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125907840344261) (lf 1008922871877861460) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 108863999754248) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 104465953177648) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 109963377180726) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 137999446966280) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266164902) (lf 7231844329804901122060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 8781623070961850581072) (lf 3252619) (lf 3252619))) (node (node (lf 130303739076749) (lf 12483117114) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1130525563267301412) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 127555697704980) (lf 1859795) (lf 1859795)) (lf 14227767307))) (node (node (node (lf 112711552835717) (lf 1116978477548617756) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 126457259802696) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 720658405899026440) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 8560145022098342395936) (lf 3227927) (lf 3227927))) (node (node (lf 981886983818403986) (lf 8412670155297269645356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 56630687899719) (lf 1026943867054456918) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 1044942872669356040) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 1071984262045827120) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 8412697182392592056374) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458639373) (lf 1130493675819008012) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 8781415867995595816972) (lf 136904835899593) (lf 136904835899593)) (lf 3539325)) (node (node (lf 11215908654132681342992) (lf 112157300195392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510599237829) (lf 1130525563669954602) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 720658406972850198) (lf 7986798647) (lf 7986798647)) (lf 774704902110019612))) (node (node (node (lf 5436219409) (lf 819749694476828716) (lf 5436219409) (lf 5436219409)) (node (lf 1441187618913386528) (lf 13690912844) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832803997) (lf 101165807435784) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 891802890870849572) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084556) (lf 8486511174787770613804) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453641) (lf 9150593986731289870426) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132933) (lf 1071984262045827080) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178845) (lf 8781532989073698357310) (lf 3178845) (lf 3178845))) (node (node (lf 3288637449) (lf 981886979388473402) (lf 3288637449) (lf 3288637449)) (node (lf 8707800064226900869260) (lf 138001997414420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742821) (lf 8560262104693537964044) (lf 7315742821) (lf 7315742821)) (lf 954857684640038923)) (node (node (lf 1458340) (lf 136347495612480) (lf 1458340) (lf 1458340)) (node (lf 48934106603593) (lf 1130512370872401982) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 999900282413105174) (lf 136904835801273) (lf 136904835801273)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1597587) (lf 1026906483658850332) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925142) (lf 8043699260418551283784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 999917872384557144) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986864191) (lf 7231844337501482516506) (lf 7986864191) (lf 7986864191))) (node (node (lf 12215050386) (lf 918828887084367916) (lf 12215050386) (lf 12215050386)) (node (lf 55531042054213) (lf 1026937269984608340) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 891803990382395400) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 7305793449980110340134) (lf 3506491) (lf 3506491))) (node (node (lf 1319068) (lf 900819985864589366) (lf 1319068) (lf 1319068)) (node (lf 128107668906183) (lf 136354877866086) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407277777063) (lf 6051225687487578062860) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359083) (lf 8560226106682844512324) (lf 3359083) (lf 3359083))) (node (node (lf 33538393350187) (lf 1116994970223034426) (lf 33538393350187) (lf 33538393350187)) (node (lf 1513262256791027728) (lf 1130514567479771162) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 974899) (lf 1044923081459761172) (lf 974899) (lf 974899)) (lf 524299))) (node (node (node (lf 139273) (lf 9150503880653881835548) (lf 139273) (lf 139273)) (node (lf 105015911211163) (lf 13422477384) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 84664140333064) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3514795) (lf 999887084515098656) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 9150485875051465343020) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 125358553464916) (lf 125907571875973) (lf 125907571875973)) (node (lf 8302034753247350751392) (lf 127555697704968) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293511) (lf 127555697705008) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 112162400469046) (lf 12013887651) (lf 12013887651)) (node (lf 12175328519691862294538) (lf 16844718088) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 57731273498697) (lf 7969732107153134878732) (lf 57731273498697) (lf 57731273498697)) (node (lf 3449251) (lf 8781650096957661364312) (lf 3449251) (lf 3449251))) (node (node (lf 129753983254668) (lf 109956934729792) (lf 129753983254668) (lf 129753983254668)) (node (lf 981901281160872082) (lf 1130507971215212582) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 991349) (lf 1071961172301299732) (lf 991349) (lf 991349)) (lf 1008926169741606923))) (node (node (node (lf 112161729912964) (lf 119857237147676) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228341815) (lf 136352864600136) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 855766396733407240) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 8560181050895361425440) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236557) (lf 981879282807259180) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504384708614) (lf 125351439925334) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1035953273856082082) (lf 1044943972181000200) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 936857586492899398) (lf 3490133) (lf 3490133))) (node (node (lf 127005875298467) (lf 9150593966940080570422) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 137998104920076) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093896) (lf 972854491231944716) (lf 136355080093896) (lf 136355080093896)) (lf 3441023)) (node (node (lf 1499315) (lf 981901273039798336) (lf 1499315) (lf 1499315)) (node (lf 120960574963908) (lf 138001997414448) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577781943) (lf 8560009908611962896406) (lf 16577781943) (lf 16577781943)) (lf 774704903586414620))) (node (node (node (lf 3422773267) (lf 8412535047308448284716) (lf 3422773267) (lf 3422773267)) (node (lf 5570601027) (lf 981896876067078220) (lf 5570601027) (lf 5570601027)) (node (lf 6510338139) (lf 936836688792256520) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 7969849213937586257956) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 1026915280154820652) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 9150612001129799385178) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062977070778040516) (lf 765688905285664780) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375457) (lf 8560181067388035842110) (lf 3375457) (lf 3375457))) (node (node (lf 1333122667527831560) (lf 102261695447098) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1712331) (lf 1130488178931875862) (lf 1712331) (lf 1712331)) (node (lf 7315693613) (lf 101165136265236) (lf 7315693613) (lf 7315693613)) (lf 11543085063)) (node (node (lf 11437260579116744491030) (lf 14630469696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769431) (lf 1071961172771455038) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 8191210135125922136086) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 837755296893321244)))) (node (node (node (node (lf 1409359877) (lf 1116978477548437532) (lf 1409359877) (lf 1409359877)) (node (lf 16711622839) (lf 9150503904843137646664) (lf 16711622839) (lf 16711622839)) (node (lf 123159866671304) (lf 76967156219912) (lf 123159866671304) (lf 123159866671304)) (node (lf 210014640652350) (lf 7453250302382673575962) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214780937) (lf 1008900880973955116) (lf 2214780937) (lf 2214780937)) (node (lf 97926681115941660810297348) (lf 1117009263874195540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179297) (lf 12348424200) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 981884780365217846) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 138001460928574) (lf 128107668971721) (lf 128107668971721)) (node (lf 127008828350631) (lf 828747003226963980) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506539) (lf 8560226107782356140102) (lf 3506539) (lf 3506539))) (node (node (lf 90673421238059478307651620) (lf 119859250413626) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085556937) (lf 1130496975696117792) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651122103079349665842) (lf 1044926379994693652) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 954873077803057163))) (node (node (node (lf 352267) (lf 8412670146501176623132) (lf 352267) (lf 352267)) (node (lf 1126004372998013082) (lf 119860189937736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 12348194824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 891813892027105312) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 8265060173910305767468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 1117009263874359380) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746396616225063072) (lf 972881979022753800) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195211) (lf 1071961172301299760) (lf 3195211) (lf 3195211))) (node (node (lf 6778363941) (lf 116560447045686) (lf 6778363941) (lf 6778363941)) (node (lf 119860459299010) (lf 138001997414408) (lf 119860459299010) (lf 119860459299010)) (node (lf 7047274569) (lf 8560036924712169029644) (lf 7047274569) (lf 7047274569)) (lf 3187075)) (node (node (lf 4228243499) (lf 109958276907072) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076869) (lf 1130525563401519142) (lf 51133264076869) (lf 51133264076869)) (node (lf 991351) (lf 1044942872669356052) (lf 991351) (lf 991351)) (lf 123152416636939))) (node (node (node (lf 1140957193) (lf 1008892085552283676) (lf 1140957193) (lf 1140957193)) (node (lf 1564858) (lf 8412670172889455689804) (lf 1564858) (lf 1564858)) (node (lf 15101305051) (lf 972859988789870600) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 747687701318516772) (lf 3277083) (lf 3277083))) (node (node (lf 51129505521677) (lf 11543429164) (lf 51129505521677) (lf 51129505521677)) (node (lf 126457260597442) (lf 1117019159478976598) (lf 126457260597442) (lf 126457260597442)) (node (lf 107598678076773038304280612) (lf 999913472794427400) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424599) (lf 1044949475108126800) (lf 3424599) (lf 3424599))) (node (node (lf 15436529831) (lf 9150611981338590085174) (lf 15436529831) (lf 15436529831)) (node (lf 130305886871693) (lf 1130534357749841932) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076801067) (lf 8781505939988143390732) (lf 61030076801067) (lf 61030076801067)) (lf 819740897712504843)) (node (node (lf 12550856883) (lf 116555346772032) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 122053643190320) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 8560036930209727168534) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 8486276978811053899804))) (node (node (node (lf 14161207443) (lf 837764092986343468) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 1008918473831350348) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 747687700647411720) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 101166210220070) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 11543593004) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 136354072559706) (lf 48933166948361) (lf 48933166948361)) (node (lf 1062977070777794724) (lf 882782497342128140) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3514795) (lf 8191291221909447508030) (lf 3514795) (lf 3514795))) (node (node (lf 58827831861283) (lf 8043699252721969889338) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663175) (lf 1130507970141470742) (lf 1663175) (lf 1663175)) (node (lf 15906480301) (lf 972859988789870612) (lf 15906480301) (lf 15906480301)) (lf 102260353220619)) (node (node (lf 11437512784544503480342) (lf 123152416636992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901719) (lf 1130514570432561222) (lf 8120901719) (lf 8120901719)) (node (lf 958557) (lf 7674728322658879438870) (lf 958557) (lf 958557)) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 548883) (lf 9150422815860589019164) (lf 548883) (lf 548883)) (node (lf 135802505339063) (lf 126450951569472) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 999910175803162698) (lf 5973385289) (lf 5973385289)) (node (lf 2105595) (lf 8191246163922941165590) (lf 2105595) (lf 2105595))) (node (node (lf 5704425477) (lf 8264979109117012951084) (lf 5704425477) (lf 5704425477)) (node (lf 15235342531) (lf 9150611993433217990732) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 891802890870751240) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 855785095410728998) (lf 3408183) (lf 3408183))) (node (node (lf 6509830175) (lf 837769592020877366) (lf 6509830175) (lf 6509830175)) (node (lf 57730333745161) (lf 1117015860944126048) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808136231) (lf 999876089398591500) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 8781623061066245931070) (lf 3457381) (lf 3457381))) (node (node (lf 102815948431523) (lf 8043735281518988918842) (lf 102815948431523) (lf 102815948431523)) (node (lf 1958111) (lf 1130534358420930582) (lf 1958111) (lf 1958111)) (node (lf 1648378493627318318) (lf 891797393312530452) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 116553870213127))) (node (node (node (lf 13221601413) (lf 7822338307344378200092) (lf 13221601413) (lf 13221601413)) (node (lf 34638576050203) (lf 954873079279550536) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278171) (lf 765688905285599240) (lf 51133398278171) (lf 51133398278171)) (node (lf 3187075) (lf 7969903251635556663322) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 1116987273641459756) (lf 5972860937) (lf 5972860937)) (node (lf 125907840311491) (lf 119860995244116) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961569) (lf 127550328537096) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506497) (lf 1044936280029069354) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 12214337590) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766045380) (lf 16844488712) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9076870068535266394278) (lf 8191048000041778364428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359091) (lf 8781695123058330501190) (lf 3359091) (lf 3359091))) (node (node (lf 95119232770189) (lf 9150611983537613340730) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 137999715532836) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 127550328537108) (lf 2056419) (lf 2056419)) (lf 1008918473160097803))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483659030556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362575917) (lf 8486529204579442917448) (lf 4362575917) (lf 4362575917)) (node (lf 6510321755) (lf 118753161543688) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 7674701306558673305632) (lf 3260687) (lf 3260687))) (node (node (lf 102265051635858) (lf 954857684774584364) (lf 102265051635858) (lf 102265051635858)) (node (lf 8412670172895966150788) (lf 119853881704534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806307) (lf 909834881834975240) (lf 6778806307) (lf 6778806307)) (node (lf 3211601) (lf 1044949469739221040) (lf 3211601) (lf 3211601))) (node (node (lf 15369347237) (lf 12214517814) (lf 15369347237) (lf 15369347237)) (node (lf 51132458688581) (lf 138004279394312) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835916005) (lf 7674611223571009454092) (lf 136904835916005) (lf 136904835916005)) (lf 3441021)) (node (node (lf 4362477615) (lf 981896874993221696) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726246480931749908) (lf 1130512369530224682) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 1044953867785797652) (lf 974935) (lf 974935)) (lf 868363))) (node (node (node (lf 5435957257) (lf 10469851164) (lf 5435957257) (lf 5435957257)) (node (lf 1441187619047702576) (lf 1008918473160179788) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 909811792090447880) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 7969759141945038684196) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 119858310889516) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 8486511200076538052698) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474425509) (lf 1071975465952673800) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473755) (lf 7674728344649111994430) (lf 3473755) (lf 3473755))) (node (node (lf 3288653833) (lf 918836583665762362) (lf 3288653833) (lf 3288653833)) (node (lf 130305886822541) (lf 138000118136852) (lf 130305886822541) (lf 130305886822541)) (node (lf 13355929156955920744490) (lf 7969903243938975268876) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 10469212171)) (node (node (lf 12416606373) (lf 125351037157440) (lf 12416606373) (lf 12416606373)) (node (lf 103367511405016791359471638) (lf 138002266783818) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775325369) (lf 1044917583901753366) (lf 136905775325369) (lf 136905775325369)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1335429) (lf 85767678853148) (lf 1335429) (lf 1335429)) (node (lf 105015642742935) (lf 136347495776320) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 1130531063778312272) (lf 8120967257) (lf 8120967257)) (node (lf 2105565) (lf 8191327228716233981974) (lf 2105565) (lf 2105565))) (node (node (lf 1237138) (lf 102266124582956) (lf 1237138) (lf 1237138)) (node (lf 55531042021443) (lf 136353133035596) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517664) (lf 101166210138120) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 8191210143922015158310) (lf 3359035) (lf 3359035))) (node (node (lf 4362346513) (lf 837769593363054646) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125765) (lf 1117018059967381604) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777123) (lf 7231799293808627335180) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408231) (lf 7969885260326791331908) (lf 3408231) (lf 3408231))) (node (node (lf 12483649698) (lf 981886979388653626) (lf 12483649698) (lf 12483649698)) (node (lf 12396644407632368042000) (lf 138001058578458) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958515) (lf 882793492458504212) (lf 958515) (lf 958515)) (lf 123151745286155))) (node (node (node (lf 319495) (lf 8412634117704157593628) (lf 319495) (lf 319495)) (node (lf 11584834534455803985946) (lf 1008916274136924232) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955625001034) (lf 936825693675814920) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326211) (lf 8560036935707285307424) (lf 3326211) (lf 3326211))) (node (node (lf 1261056276323024904) (lf 8265042159511796252716) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 112713432342661) (lf 123159530176596) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441441) (lf 114361557975048) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227973) (lf 107764488110128) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 8043699250522946633782) (lf 11476983971) (lf 11476983971)) (node (lf 12175256454401242972170) (lf 137999715434504) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 9076870067985174806694) (lf 7305631306099873546252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 8560289163674697580624) (lf 3375481) (lf 3375481))) (node (node (lf 129753983303844) (lf 136351925076026) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916691) (lf 1130534359360454692) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 972881979022753812) (lf 1859763) (lf 1859763)) (lf 123151745466379))) (node (node (node (lf 112711552966797) (lf 8265123215508996046876) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356244535) (lf 9150620998433449492552) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 747680004065902600) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 7969876233336327274528) (lf 3326231) (lf 3326231))) (node (node (lf 119859250946194) (lf 8486457131592242069548) (lf 119859250946194) (lf 119859250946194)) (node (lf 12027664485213765386246) (lf 123152416637014) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369789603) (lf 936857579513495560) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 1044939579503476798) (lf 3391829) (lf 3391829))) (node (node (lf 3691307043) (lf 119858981978166) (lf 3691307043) (lf 3691307043)) (node (lf 100344827939109294114947140) (lf 1130494775330652172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355080093924) (lf 101164465389580) (lf 136355080093924) (lf 136355080093924)) (lf 3359103)) (node (node (lf 1466419) (lf 13690830912) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 1130534359763107882) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986667575) (lf 828750302432985110) (lf 7986667575) (lf 7986667575)) (lf 7379472334386467536924))) (node (node (node (lf 1204243) (lf 7527091331768779194412) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 1117004865827684428) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 855771894291628040) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 972867685371478052) (lf 3227943) (lf 3227943))) (node (node (lf 120956816408716) (lf 1008900881645305900) (lf 120956816408716) (lf 120956816408716)) (node (lf 57730333745223) (lf 8486529214475047567450) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132901) (lf 675616911396077580) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211615) (lf 7674737351848366751806) (lf 3211615) (lf 3211615))) (node (node (lf 7046832165) (lf 1008908577555349562) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898132620) (lf 138002265882644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742797) (lf 8781623033578455236620) (lf 7315742797) (lf 7315742797)) (lf 94563771711499)) (node (node (lf 1507492) (lf 1008926169741606976) (lf 1507492) (lf 1507492)) (node (lf 66526426882133) (lf 1130514569895690302) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315186392) (lf 1044936278686892054) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 8412535038512355262492)))) (node (node (node (node (lf 1597603) (lf 1035913683047809052) (lf 1597603) (lf 1597603)) (node (lf 9076626847213796245654) (lf 8265060189303468556360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026697) (lf 1130531064315183192) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986733119) (lf 7305631313796454940698) (lf 7986733119) (lf 7986733119))) (node (node (lf 2214780949) (lf 954857684640202796) (lf 2214780949) (lf 2214780949)) (node (lf 55531042086981) (lf 1035944469373567060) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 936839987327189000) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522875) (lf 7674728331454972461094) (lf 3522875) (lf 3522875))) (node (node (lf 1835169) (lf 918834384642506806) (lf 1835169) (lf 1835169)) (node (lf 119311039013061) (lf 16643981418) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805324288199) (lf 6125012663782550487052) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391851) (lf 8560262135479863541828) (lf 3391851) (lf 3391851))) (node (node (lf 26941055131661) (lf 8265123232001670463546) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432137) (lf 1130517866014703642) (lf 14027432137) (lf 14027432137)) (node (lf 811091) (lf 91262686642196) (lf 811091) (lf 811091)) (lf 136347495432199))) (node (node (node (lf 598025) (lf 954848888681562140) (lf 598025) (lf 598025)) (node (lf 102816351084699) (lf 1117002666804428872) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287405265141786) (lf 87963077869576) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 1044923081459892256) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 7822338316140471222316) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377247941) (lf 9150611997831264501844) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191840) (lf 882809985133166600) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342663) (lf 130854232637488) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 8043735279319965663286) (lf 15235113123) (lf 15235113123)) (node (lf 14698520779) (lf 16845832200) (lf 14698520779) (lf 14698520779)) (node (lf 7047274597) (lf 747674507178983436) (lf 7047274597) (lf 7047274597)) (node (lf 3473785) (lf 8781695132953935151192) (lf 3473785) (lf 3473785))) (node (node (lf 3288719403) (lf 981894675969933376) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 909834881834975252) (lf 958565) (lf 958565)) (lf 1026940568519524363))) (node (node (node (lf 112161730035853) (lf 9150566931048665137180) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228341791) (lf 954875276960628812) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 882787994900283400) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 8560226086891635212320) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521691) (lf 1008900880974135340) (lf 51129505521691) (lf 51129505521691)) (node (lf 13490512067) (lf 15301640278) (lf 13490512067) (lf 13490512067)) (node (lf 1876069) (lf 1071965570347876360) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 972886383511928902) (lf 3539285) (lf 3539285))) (node (node (lf 12215181474) (lf 8486529194683838267446) (lf 12215181474) (lf 12215181474)) (node (lf 114912724082829) (lf 1130507969470382092) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080077512) (lf 1044912086343614476) (lf 136355080077512) (lf 136355080077512)) (lf 3473791)) (node (node (lf 1532083) (lf 1008922871206674496) (lf 1532083) (lf 1532083)) (node (lf 120960776315076) (lf 111058526748720) (lf 120960776315076) (lf 120960776315076)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929)) (lf 8043555121041219354652))) (node (node (node (lf 5570256915) (lf 819749697295401004) (lf 5570256915) (lf 5570256915)) (node (lf 5033746499) (lf 119860458373196) (lf 5033746499) (lf 5033746499)) (node (lf 6510338135) (lf 972865486348091400) (lf 6510338135) (lf 6510338135)) (node (lf 3309867) (lf 8560145024297365651492) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874309) (lf 126458467762266) (lf 57729796874309) (lf 57729796874309)) (node (lf 1062977070778040484) (lf 76969035333644) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408225) (lf 8781541996272953114686) (lf 3408225) (lf 3408225))) (node (node (lf 1400875) (lf 12482773050) (lf 1400875) (lf 1400875)) (node (lf 1712327) (lf 1130491477466808342) (lf 1712327) (lf 1712327)) (node (lf 7315497005) (lf 855766396733407252) (lf 7315497005) (lf 7315497005)) (lf 954863182198259723)) (node (node (lf 11437512784544503578662) (lf 1117012562409111616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288983) (lf 1130534361105285182) (lf 6510288983) (lf 6510288983)) (node (lf 1153058409375531192) (lf 8560145016600784257046) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 7527109337371195686940)))) (node (node (node (node (lf 2483101701) (lf 7822320292945868685340) (lf 2483101701) (lf 2483101701)) (node (lf 16644513974) (lf 954873077937373256) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007636) (lf 693631310173929480) (lf 136354476007636) (lf 136354476007636)) (node (lf 210014640521278) (lf 7674611231267590848538) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5972959255) (lf 1026915279751872556) (lf 5972959255) (lf 5972959255)) (node (lf 112713432342723) (lf 8265123246295321624660) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490641) (lf 104457765781512) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 8191327237512327004198) (lf 3375425) (lf 3375425))) (node (node (lf 3422855203) (lf 1008906378532094006) (lf 3422855203) (lf 3422855203)) (node (lf 972891882211819716) (lf 138001997799494) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805726941351) (lf 7010456379322219577356) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539307) (lf 8781587036667273412678) (lf 3539307) (lf 3539307))) (node (node (lf 90673421184014633310388236) (lf 8412724206189379584058) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123159329734856) (lf 137999447097376) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056439) (lf 909820588183601172) (lf 2056439) (lf 2056439)) (lf 1026930672914726923))) (node (node (node (lf 614411) (lf 954848890023739420) (lf 614411) (lf 614411)) (node (lf 1126002723126591642) (lf 9150566955237920948296) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 104457765552136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 936849888300892192) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 8412634126500250615852) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172896167502018) (lf 136353669906516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 999903577189629960) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 891820483057057840) (lf 3457357) (lf 3457357))) (node (node (lf 11611185315) (lf 981884780365398070) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 138002265882632) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 7010528436916257636364) (lf 66527500738633) (lf 66527500738633)) (lf 3219847)) (node (node (lf 7449468971) (lf 13422362688) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1130534359494672422) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 972886377069330452) (lf 8121147495) (lf 8121147495)) (lf 15033171979))) (node (node (node (lf 3288473613) (lf 123155772080156) (lf 3288473613) (lf 3288473613)) (node (lf 1564854) (lf 954875278302806092) (lf 1564854) (lf 1564854)) (node (lf 14832853205) (lf 999881586956746760) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 828753601907441700) (lf 3293467) (lf 3293467))) (node (node (lf 85837127663781805736280084) (lf 1116987273641639980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 868438) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 1044949469739221000) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490135) (lf 1044953873154637912) (lf 3490135) (lf 3490135))) (node (node (lf 126456052375714) (lf 126456051843126) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301381) (lf 137998775795732) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076604459) (lf 7453367388276404027404) (lf 61030076604459) (lf 61030076604459)) (lf 837755296490422283)) (node (node (lf 12282388643) (lf 14227767360) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 138003608223792) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693419988130267224) (lf 101165136478230) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 94568469331996))) (node (node (node (lf 12013756563) (lf 7527109346167288709164) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 123158993305676) (lf 14161584323) (lf 14161584323)) (node (lf 15034212570) (lf 90163174998024) (lf 15034212570) (lf 15034212570)) (node (lf 3457325) (lf 855775192826642470) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 1116987273641803820) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 125359358771296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 891789696731086860) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 8560226103384309628990) (lf 3539297) (lf 3539297))) (node (node (lf 90067113590792198824411146) (lf 8265060181606887161914) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827019) (lf 1130512368188047382) (lf 1827019) (lf 1827019)) (node (lf 130307430383788) (lf 1044917583901540372) (lf 130307430383788) (lf 130307430383788)) (lf 981886979388424203)) (node (node (lf 105015777091763) (lf 15033172032) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 1130517868967493702) (lf 53332287332425) (lf 53332287332425)) (node (lf 893021) (lf 7969876227838769135638) (lf 893021) (lf 893021)) (lf 8264979100320919928860))))))
set_option maxRecDepth 524288 in
private def p27654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f41968184a0b318645ef5057854e13ea82ac6191799414e1ba8beea0a32d940dc8bc4a09b41340e181c5176941365df81c117ed402e8058c08a09704a40b18bac974f058c5d350458abe266a34cc69900b51ca63a287290b3940be1298906973b120423f46078c16181c01e803f173a2f24817837507c212e45e584890f5d2d960de81b717a5007600e8b64a08707145e7503d89fe05627f6c619179d1a6632387210d3118a6005805b1fda18a233bc6f30ced2e9e2fd8ba70c4e2f0280dcb9b044e2f3a357c72d0d5d1ade34e86b69fff406c02d4fef9782089c5e94fd5a09209b25c7c1271ffd2d8e113817e96c3111c1d3847308612d7e01e817e8bbb2d842ee8b631fea3fba487c5b5208917768218b611fc2243c2d5904d0e6605342ee81eb043a2e3c47f473380263f522eecb6316c216f47f085a70c12041482584f516be1a8c39a87330bb92d7e828903c8bbb16f42da85dd014e02845af5051851a16d42fc8037209e27cc4de82b113ba10241d284490bba18d41e1504f848e0724136504d8bf217ec00680cea09714c42da8b611fc22d8c08290450e661cd4351903d171f2e3c5b4cb6901322dea81ec5fb111a40f4451824104d12e3e0e48a0c96ef0904128826696eb1d4c348c7450d212d8e5b08fe116ea3f845bb809916c52dd6051809d16bd2d865ba8b608c7f19dc379863e96eb2e3c5958b75121d41265c886a296eb02645ba82090d932e240b38b8c8c6318c43645047827607b281fc5db2077181439887450e85243e81f890f20753f3e2da83a5081211247e746358c6a1b527cacf95091d41162de85daa07f17ec12d8b7d207e2daa821c5ab03d941063a986e38e8a1b8a81fc09916712e4639a87328c93192402d4b7d97223f845be4fbf8dbe1bf43ac46cf8e8a1b3a487c5fb1f7e243a81dc5fb207540f62fd888d04a2228a81dcfbf12e940e65cd90378c322e627dfc25504a22492347c2671f7e1a3a487c253121d40d62e384770c3d40ce2998f64a013074412a822ca0032e2c2af8b949ee73dcc5954101805a2f345e39009020240025d2c16d174940c627f8682a05f2f241be8bc6a05b04842838152a057019402f8b24a05305840b38b2ea04f08140495025967e0df459e50238abe2ee2316c02d00b618b404650218ea21a3a80fc4ad022d3d9e2ce86051ece1c9a80ec61f0e9f18147b3874e8c731c0431c874f0c3d406e320873d0c7540662fd85f915ee26ac05a8864a02f1adc318c05b0c62192a315c62b202b191402d50138e5a1aca16ac27707c20b52808cfd5201f004c0c74b9f9fea2e7a806cbd906fa2f52805c37d1801402603780731faa2e2a0e6c06d03991a0e5068583141118b6326872d0c89073602d8649039a18b4341500781f203f45c2500580da01945a050038b5607aa800c3e101193ffe10181568cbb1c8432e4ffd8bf63fee097818e9ff317ec101825a9fef07c412d4ff581ca3faa7f9c16717c13fc639f86589fdf18242fd81b117f706d4313c129031d0d5e19f837d06b60d5c6018bfb182609c4170862706fe306a313c03101fa016c32086450c4e18ac36286b3071e11cc1674fed8e7e190a7f5c5fb0bf2032a7f4c167177d3f9e2fd825c9fcb17ec0c546718c5a19c27f1c7530e2f1d1438b4fe18bf617e47ee4fdf8bf6081412d4fdd80f2033a7edcc0306fa302a7ecc12702ad3f5e09381589fab17ec2fc80ce9ea716f47a9468d855611ac1e746378c6e1a32099c131026616ca7e9c4171fa3152c2f74fcf878a1b542ee86358c6a1ce27e6c4530216123a7e5c72f0c721d3c7e4c5bd0c3d3e867d0868e8c671ccc31986a304cd3f1e0ea81ea9f8b174c7e1c21d0be53f0608983f7091d3efe31c869e9f7b1a7c7ddc6390e9e3eda7dcc129004a05327dbc5c90c3d3ed613481f91f671a7c342c7510d093ec62468faf8d9e1d1437b4fad8b6a17727d5c4610c253ea604581f88e571cac2ce46658cca1b4639a86d09f4f02c4329c6350ca53e9637486fd0d293e8e36686e18ea21b827d0c7510e5d3e7e319868903f13e7636686d98ea21b627cdc5cf07ee022c1f24f99882a188c2f74f97891a3e5639987350df13e4e27a8611079d3e462e4825303ed3e3e2dc83ed07460f0a7c6c00d002a0b02095c12b025208fa7c5c23f1f1304a40c44f879f0e336c1758cd08bef188c2fb4f879f06337c1778cce9f0b188c2ab423f8bf608fa7c1c30105d233527c0c5110a2e16ca7bfc1d703d13df62db84e31ef7181438287350e8d3de6095812d0b653dde2e885f49eeb119c1b944a98afa184a24fc4b10952184a24ac49f092a184a7b9cb3f08562d127b8c60504ce1d0c3a286a09edf052c0a180189edb170c20785dc9ed711bc3094f6988960cac2b7842f0c0a1b847b3c7510e813d962da85db09ba3d8e39887038e8a1c0a7b0c6050cfe1c943a44f5f8afa3d7623386129eb7112c19584349eb3111c2184f57810203aa7aac5b50b7a14ac29785310b023d4e2ed861d1ea31cbc7a7c7510e9d3d362da85c107fa17727a5c08101913d262d685a302ae14aa7a3cf47155e0fbc5684f4787ea100454d4f458b6a170c2ee4f439e86090412488049e87206c12289769e83277c12388d29e7f092412588a49e7b206c12387de9e770eb41d7801884570744127824104553ce62238473074e10ba2ecc5b50bb1) (q (ReplayFast.packedGroup 6 0x1bc5e185fb0abe26a4283826e8c2b01bc00d8387178610b40df837f007600ac2fd80b700b6191439686b30cde2d34090850720ee054c7fb8bee885b01bc315801b070e01bc5e1837f0706169c2cf852f20f2070405b8bf9085317ec4d541c19fda06ec0e18bb2837b0de41c18bfe80df006c037819580ce01941bc8bda830b089c0c1c55f1359047632c86750d7a0472037c01b06fe01ba092c2f9071d048e132897480df01bc0de80fb003600ec015805b0c861cfc32c86750d7a048c092811d07062ff2092c12300360e0c1c38c02824701bc0de803b01f600ac02d86430e7e196433a86bd0382047459086450e5a1acc320873d0d8a089c00d847106f23014176903d030a05fc5ec8bf9032a0b441c882791ed1047611381bd01f600ec2168429065a157c198818503060cfc2bb8005023a049409181910c2a02e4068824b00863d9c58c8b1b16bb009402c41c180362d740e0838718152d765ce8b5896471d4c30d41c180de06f401d80fb0056016c322872d0d66190c39f86750c821cf4362822700362c8c83b81c109fe0cfc195834520c2060c0c8838700aa2d725cec06f037a00ec07d802b00b6190c39f86750c821cf4362822700362c8c0e0832b030a04841c38bbe96470de41c38c12838317e41768b9d071d01be00d837f00de071407d801b007600ac02d86410e7a1b140e08ffd16463ff42fc837917960bb47f9c47f09020e520e0c06f003607047f9801b2032416e1c18bb6a0330e0c8334ff3838a03ec7f6cb59007630645d98fdf8bf6063c0948ba4983300ac02d86450e5a1acc283907706f241ba0e0c1c5007603ec015805b0c8a1cb43598bc917620704591c383178d0706283907706f22f2a037c01b070e2f3c7fe8bae803f06e40e08bb2803701bc00d8b231fe62eb45f9801f1fd92eb660c803b01f6089c5d64c1980ce41b25d6cc1b037e3f7c1be8c010056016c322872d0cde40645ef8bad17f317ec2c189ac975b00ac02d86450e5a1acc321873f0cea0b440b9816d001209c460c8bad02fe2fe409384f1005206440a6504b867a0cfc1c85019983606fc600802b177a0484283815303e207cc0498b849fe7006c8258bcc9fbf0df460082ed20d92c8e00d8b2300ca2f7a591c01b18122c8c5f98fdf1fdb416c5de4fdf8036007a591c06f0036306c01d802b01f6071402d86430e7e196433a86bd1fbe3ff45e6855f044e2c8c0c2800501713f7e00d907e803f059c5ef401b80de421400d8fdf003e019c7f39068803f006c03790851fbe2f0c0df80fd007600ac02d86410c8a1cf439686c50d663f9c832801f20d13f7e07e803b1fbe18640de802b00b6191439686b30c821cf4362837d1806007c8354fdf80ce18648354bf784ba2fb25a6c5fb04df09745da401f80560bb42fc847908ea0b3c1c7826f067e0cf200dc01f003618ae7fe8fe717890d5e5da816717a5006e315806f003e2f0c84285fb169a006c12e904c803717e42fd818f002e0cf419f83750252062c0c8859f06fa169c29780fd007600ac02d86410e7a18ec362801b06ae013c23a901907262eec2838bfe97873f9c5fb462b803e42141be806f01fa00ec0158bcf17622f140e18b4d0c5619342fd826103e204045bc8fdf17852ebe7f98bbe803f42140378b4d003e3ff47f64b4d80ca019c1ba8bda803f01bc126904d210a03f401d802b00b6190439e863b0c32007a00dc01b008d0d5e5a781631699007e01d85f90bf62f3c0c5818f0322005c094833d175e0cfc1ab801f008e2d72842c06f085617ec840908384ba2fba840c619181501be1c0837b00dd41fe5ef8167177941de015827720ed41f6015907785da0b42037c06f181230341c28c0120fe2fcc8258bcd20fa41dc803507d85da01bc6048277005641f4033803b00561acc396864500b606dc5ef507f80de0e1460082ed04ee019c01d802b01f6412c5e681bd00b6191439686b320fb0b4483dc4ff0b11412e2fd904a96ab019402e8b54a0f32f040b38bb0a0eb06547b350738d8a0e42838cbbb20df059c5ed506782ce2f525accbd90c5b059c5dc406f86f601bc837842b01fa00ec2fd838507022ff45f79073180a0984833806703e201cc1f0862d036e2f62037c37b070241bc0de806f085603f4838803b0056419c602807300ce016c32086430c8a1cf439f872d0d8a196433a86b301723014033838517fa0bb481e8b5902fd01be1bd907120de06f41c0803b0856301403380fd0056016c322872d0d66190c39f86750cb2190439e86c5070a2ff4176903d02fe2d6405c806f011d40f6015811b00120484168903d17712d66068860b0c1206445ac805100ae009c1b44b59980a2d640218475071d41c683890751fce2fca838c38120e210ac7f38beea0ef3f7c5f450758bf6089c5e6904b9ffa063c8258bbca0e72fbc7ef8be6a0e3089c837c42b07022ea62fd8bc91ffa063c5dc812902c62ea2836c375181941ae1ba8c12a0d32fcc5f8842b20a5417e1f0898ea0ab41545e2464b8c96016a591c44d044e157c215842d065a060c0c2833116461854125905ea0cf2e142158b80a0c7410c831506597da2fcc1be842b17dd418e5e281bf17ed415682a8bcea0c3003c0ac505f824a048c2bb8f66a0bb0f845c050018bba40045cd43358abe0cd2821c1bd2085416e7fc8be8865b06f411380070012) (ReplayFast.packedGroup 6 0x60c00e862d2019007601a904d020202347f28191007e3fac06880631fc200ac02d86410e7a18ec5b48167003a01145a781a717490236046826e830700d40c18ffd06663f841124075838201d42af8260838307045c3425797b22f042af8be0830700d482681830bf217ec06780131fc217ec19641838596167c2d3852f000e2e6c5ca8b890a0e060c12b8428830700fc0038b8d00ca306481b406380c601945cf8b548203001c3644035870a0cd47f081010bf617e419a80cf0026063c1148fe1000e0e1c037837b006a056427f8515030508a65b290511781060e1148c0f02e62f6a01ac37b20e22d6400f8007070e01bc1bd818300690cd6003838700de0dec0c18385171a2e545cb8b93037200d2046cfe1000e17742af808c84df3f841374333800e4002196c18f04490b4e30c900a844b001c2ee808d04de157c05e417b8bf617e40678013031e3f8400385dd044a0dfc0bd80ff170e2e040e0c55f16f105ee82180070bba08a40e0817b0a0e09be5c3826181322dca114c067003602f2112c2cb0bf617e40678013031e410c00a82ed00ce0e2c003802b00de0e2419e833f20aa00f4107c05b0c821cf483941c1979e141c5d841bd800e40e20cacb7d01322daa0c1c00700c601740338ba316b63fd45cb4103970602645b8410196fe02645b640bd970202645b7408d96f201d604c8b6680df03fc0818b851fc22e6201ad07b003700ac01f901720ed001e01a8fe7000d00261be852e800f01d4037801b007600ac0c1808d1ffa414402d86430e7e196433a86bd017a06540de810117862fb41be8bef0abe0cd4199800700120cfc05d818101a206440cb805716ad06f60ca80bd00de060c01d802b00ea02347fe905100b6190c39f86bd003606f45f88bc31752414a0dec225032904061138100832b01bc0468ffd003606f40468ffd00de2f2c5e280bd179e060c01d802b00ea414402d86430e7e1af41bc8619175902f60378183007600ac03a808d1ffa414402d86430e7e19640ca80bd06f62fc205ec06f003600ec11380bd00e20dec5b841959ffa0dec5e5417ba0462efa046c075011a07040bd8195177e416c13741c182f601d4165820f0382167c2d3852f003617e42fd899b1332160c5d7420f80ea06547ef8bb0832b059c03a418381f610b45a6417b86f601d4037818280eb3f9c03a806f17b60de4107407580de0dec5ed406f9fce01d4037801b04523ff40bd85f917862fb45e2837d032905ee7fe807500de006c0598261070605ea130c5f90bf62e745e3422984c2023400d806f00ea08a41c181670cdd09be30c8bbc82f72eec30c901b02f508a62d3859f0452300a130c07500de2f4c5ea8be10706416203ac06f0bf601d413082d304062eda03ac06f003600ec01585f90bf609bc1ab8ffd20a20e1c1c08385169a2c7c5fe8c0117da2f1c02d82270c86266c39f855b0ac2185c32c86750d7a0cb405e832f000a01dc03a834320ea05fa1abc06f05a709bc1c280b684df0e145ea42298a5e1852112c22702f5083e5e9905917c10706113808d82ce2ed2037c01b0bf207047fe806f1fce023407d8b4d17862f141bf819597de157c57c408d803607047fe806f1fce418c176803b005617e402d86410c8a1cf439686c50d6602340bd8227045208945e18b1d15f20e541c8855d0ab2160c228907d05a6171c13c8f6682f7006c080c5f90bf62672046c5f9178a2f3c57c86190b062f3483b837f179101be0e085fb070e01bc5a6826f200d01be1c0838703823ff4176801b005617e42fd806f04c207c4101820f020202340db8357158e05ec4c7408d85da00ec015805b0c8a1cb4359864d011a2fa40ca905c86af2f7c1f08b7a82030b2c5e68bc916f209dc08083e10c9e1adc167406f870200ec0158be5070207047fe803b00562f145e081b900dd0706165801b0b4e167c1ab852f038203ec5e186158bf22be42c18af683833f9c1ab8ba7038205dc01d802b00b6006c3158be702ce18545de4be78596167c2d3852f0bf217ec5d98fef17c2141c4cc462b97ce059c3158bb497cf2f4c30c8be0974f3f9c82641c18bf60e2c1ab9079031e005c165803b0056016c320873d0d8a2e9c5f3838903823fa25f3c2ed0bf2412a1abc38706ae03f483f43578bf609741ab4195807600ac02d86450e5a1acc0ca4ba7974e2eca1abc38106ae00ec015801f00dd2f965b2806f80de016a0dec1bd17ca2f9c5f9861917752fce5f8837717d92f9e5f28c1306ee300a5f2c37b070a2ffa5ddc5f90bf630045e68c1b06fa089c8228c08975b006c01d8c1b179a2eb45d48c08976f0e145f24ba984ee0cd2046c2cf000e09dc0468b80973b089c4ce4b4d81f603f45f9406fa0f6191439686b30c861cfc32c907720fa01bc5f74b218b6a3d4a58dcc0d0c32304a58cc6b113531cfc35e466f977a18ae30c8bbe832b41ec83b406f81f6006c01d800704ee02f41138ba88037006c0ca806e885b0de45f8426f841e098205bc167176d01be2fd806f00360e0c05b8bf68307059c5dd40b78bf601bc00d8379016e09745f840b780de006c1bf826f016e2fbc7fc8be6816f02dc037801b070e2f0c21685fb030502de01d806f00360e1c5e1842d037e00ac05b805b0c2b190439e86c505da17e47f9426f80de006c216837f0bf61854841801b070e167c1c185a70a5e))) (q (q (ReplayFast.packedGroup 6 0x2d0e31184650c252d0623283ce967f093481a4b3d85560f5a59dc59f0c252ce61e785ad09e91a361d5868c966f0eac1e74b1f882a2cb2164c241163d0afe15f801105912cd62d784fa966718541d44b318c46184a597c475088e123a596c45f16570eac1e847118ada1c42594c0c30d352c9e367870309b6165c1e1443788f210da592c3ab07a92c7e128822e963b051c0f64b1b83ae07b24cdc0c301dd266623b83f5091d263e15883d692db1b441e14885871215842b347818b5a13dc27a802904fe0b023a8c4711f911d3615b84fa8e97093411d474388c61d0a3a4c59d07511d1e36784770e8b1bdc246474381860b4a3a0c2b11f251cfe26780188e7b11d421947358c2a1cb639c8fac8e571b441e247278b7a3eb2392c4cf099a0062383c4530e0d1c8e20083c3051a03c41b981050716124a390c3ab04ad1bc622486f08e3741241344715a07617622adc55b0dcd1c4e0eb82388e2300fc01e86f28e1b2e4438c4707807600e4124810d01c11c165b086fd8dca1bee5c88fac8de7130c2b346f1874a10d2376c46104c1014e013805280bb019c02e80651aa51ba623480f08dbf1b7c76182fd1d7d1b7e17382f11d8112ee2be8370896b12ec30784b48dbb13c416182c70636117c1e846d5829a07640f544d589aa16ca143c287050a16ca365c49f02311b2614082c08d8b19a4372842e8d830e9421746bf83aa07a2250c4a1022d1af623586128d7716bc0f546b985020b1235bc46b07a11ace0f385b28d5b17b42ab46ab835a184a354c01705851a767bc814c8d37075c11f469784e20b42344c64508511a0e7bd84e08d030d8c02a467f88d203ba33dc4290ceb19141344281850209fc2d94219875218b424642118422169410c40478072011a339c03d16c5049603381248c0f11c4303466f8a623e1a336c3031f05137e2db84de89c316dc27040b9807602e20c0c03d030102ee01d80ba85a300c4168404580720112198c03f06610b3e01882ce82a700bc0a9432f807e0cba1e4c5b907910f1e2dc83c6878b16e41e245db8b6a176a2efc5b50bbd0f0e2dc83c28cd73cfc79e44e38b6e138a26dc5b709b513762db84dc8cd31cd439546638e6a1c4232cc7350db9195e39a86888cab1cd433946518e6a1942327c7350e090e563a283948c9b1d1433d46478e8a198a322c6ab0d51190e35586968c831aac340463b8d5619aa317c6ab0ca918b637e86fa8c571bf437446178dfa1b7a30ac6fd0da9181637e86c08bbb1bf435d459d8dfa19a22b0c7250e35157639287128ab71c9435f45598e4a1ae222dc7250e0d0d0e3a8834288871d4438a44418ea21c32199c69d066510fe34e8722887b1c84378442d8e7e1ab2214c74d0c090ea63a58604872b1d0c30243918e8218121c4c7490c090d5e3a3860486871c9c2ce43358dda116a199c6cb0751002e317800a865b17447e9423b8bf608ea169c5f9087d09be2fc844084c317e422142578bf210f211ec5fb047908e62fd823880df03ec0374229800e4092112c007168507360038b408383001c59e41bd800e2cea0cac007164d06160038b248307001c5a3417f8e4a19fa0bdc57d035d048e25384af0c25040e379869a811b11dc46a40718e7a195a00fc01f000e01c459f8b39007e3fac0688ff51fc2001c59a8b2920562c9459381b9005a03fc010808d1ffe0112046c0070322065c7f28b3280e3007c7f0800716522cb404b8b26803f023403a8071044e007c7fe80070bf218242fd8b35024605ec4b681c9110a2cdc0d78127020505ee00383871ee5048e0038b3f02462d22081c007070a2cf42fc85fb02ae08241c38b291ee6417c5a24071803e3ff400e4063824e053200fc08d00ea007c0038b3e80b725dc12a8926803f001c598803b01f6007c038810300c602dc080802f06f2401402d86450e5a1acc0038379168200bc1c18b3d022e09dc28382d1093a0ba45a14123800e17ec0c28b3282430e0c297411d84a22442081c071003e03ec01d810317722f645d082650246420460481210239048e5ec8ba104ca17ec5e4822712ed040e03881030202018c08e8123000e2cb2091c01f04ca048c5df85a70b3e0e0c29786828247099407d803b024300bc2fd8379031606440d381cd02c22eaa031c07100c5047630485fb17f6062a081c0710206001c2fd8b4916662cb42af82270245040e00f85f90bf6095c5d98bc11fde2f843c0899b12ea1864129811d17be1cfc3368383205a2f52038c071020217ec0c78129000e40a4598407186f601c2080c007166902f6323805a80e3007c07d803b000e2cc45a08b33166a00bc03682270242016c321873f0cb219d40bf8191032e064c5928b2f004a2c9c028807101a202e205bc007169102360038b2a80eb001c59c4063800e2d2430c8b44808f3ffc02340358fc6094c3fa401d9666001e7f38007032a001c00e80751ffa08a41c0803506fe01ba01ac329006a3f6c1bf82d2806b17e401585fb011a00d40678063002a0cf41ba837f067e02dc02d803d00722de45e68b511fea181a05bc6410e7a1b1408182ed072102367f0803480eb00741be832900ea02dc8064075803a0e04080817b06ea0dfc58d403586fe06f200ec035003a3ff41998fe1017a00d400e8ffd06663f8400385dd1ffa01d200ec183000e04047f0801d01fe01bc1c18b7e803b) (ReplayFast.packedGroup 6 0x1cc4487505987fe1004529504b8e6217625acc5b716b1037e08680de983704345084c0b87fe10041f58a3696b315b4261888483730fd45de40018372000236ec40f183519de2e48b588a6700a436e40678a66302a002c6770009006e033801a9f5317048254f7387163dca70bc2f31c2d3c867d48f20970b14cc5c24bab87462eaa21bc3a7086d1cf6223873c85ab00c416a4bc188ca2f027a9c46320d12e6e22f9062826304c482c4b9588de3d4a5bec56d16f92e4e03c808e9717094c7db4b89807600fc5ca837d172600f45c58ffd17120e045cd85a70b3e41927b6c5b51ed941c61ae81ab20df0154836c00f031141ae2cb8434a0d3030c137506781860b4c2d8823ea0cb141c29787c48c6b18d47a65063818640e23cfc419082a1e7c14b879ca0c310542f9505f88260eac5a0505d8c9a068282dc537027a15d45a650598402056a82ac12702b5414e3868faca08b075c11d4b4f969e0904122880c9dc711248224ea79db63b8c2af8ea6a0a341345868573151541362b7856d1509412e1f783a307cd411622b8455105540f623283d09f3f175416e4f7385da3c425c1c5d509961492337cb830cdd19b65c18cdf0cda33925c1cf9f1ee5291e5258b83148d40ee094814ca0730eac16950378b660a04816c4d300312d562de8b549fe704bc0c44e619cc2059c7f9502b804e0142814c3f107ee0ff455850258ae6136a605c5bf0982302c2ed502389821bdc37a87031e9e136c280861aa03715cc7b24dd38146374a80cc46f01e1405e278900d83aa07b2805c46b07a9400680085de990b0584642500788920e941e150018e6211241d29000a00b186c7a88fac9917326c653816119152db65b684308c6718cc2ef4b6b96d6124a800c6cf07853ffe1da85b29fef15e47b544a5895612943094f119e220be417f8f1c9e233c341828f108e5b17041f186170e593fce0b18e6c9fdf13d47f6c5ad07a931c66388c7505c231ca62dc2e118b5385e1758e168c63132c27a43938c620e4a7f4c17904553f7e2e08fac9fb7059c7594fd3994a05a46724fb585de0bec6624f219e423c3c1838f109e430bf417f8f209f530b9c17982f11e2d3e7e17882ed05e63caa7cecfcb121d3e4e66a82e319993e1e0b08ca299b333641a48c2e9f07030c05c4baf88922eba5aac5d916aa1cba7b9cf7306060c147904f739e320c1c78e4e1785ca3322697c4c30ada1372296c4cb09ed14a629685a10a51348e6918e1701b234ba691c0db01a6348a7b3c5bd0c353d4e2be804f06e53cfe1288fc888370f2c20d4c6388da0f5261ac277065d308622f8612983f307c61b8c1d01aa30d260fcc1f184203646314c1f81b6034c60f4c43889e123a5f0c57517c1310662182e118813cf6223901c9d87022c6294ce985da0bac6744ec18af6184a740c3a307853986730816d1d013afe0b0816319493a7e126821a9bb73a7c1ee8dda9cd332c404f8c529c87025c6294d8d9b1a02740518d749b1b363404c8dce9c6f02747214c7998be31e404b8c489c5f094c7db8e2b84ce360e322875a9ab3118c06180ea844f089c7cd4d5398a2025c61d4c6998d205a4635467782d605cc715467388c6184a32fcda7187605ac6cb465d82ce058c734463f8af6051c59a81e88c7b132c29542278db21bd207cc0f901f63ed20dbcfb304d102e60ee823a808b3cec1e940059c6e059c71740038266055a000c227032e000c05c8001000a06da001c65f0cba19dc31e8673000601120dbc1b70c7d344e07280508cf30a2c2d94181830219e421f85869837044c60cc71b0bbd304e36886a2981f15843734c0d811e086a605c7310e06136a604c5fb0c2530162df85d898070eb41614c018986136a25cc46909710eee2cb83bb09c12ffe30880ea97cf132c5f34bfd83b607b25fdc44708ea10ba5fcc57d009e06c25fbc2a3056a00625f9c575048e04f40e481a497e3009c02c4bef8b06142a5f6cea71ab2065c75a4be988ae02145d64be78a9213d25f2c4f70b5e07a25f0c13d09c52f7e5ef8d130682343a5efc345069237f24b6c28d12d92f6e5b5848e97b30e7425e4bd58b6207aa5e7c61507852f2e22a8bbc978f11bc1b74bc5872a1cc42ef4bc39b1a360c06a8cf89783104c1e74bbf87de2ef637d8356977733d461380991a192ee62d881ec976f130c26e4bb586ae2ece5c8872697630cac2174baf874a0f122e7c5cf1f512eb61d183f107892eae22b85cf01160fc404283e51f3a0f125d4c32b0acd2e9e04481f88e9f1d3c30e4ba58b5e07b25d0c5c317412e8e7cf8754974307e47d686370e752e7e23a84308cd319a43aa472b8e560d5a599cb3307851c562da8714973b04bc0ac4b99804e01525cbc5710b060e543a98b86826b04d409b85b2971b1b8c37b848e970f171430e4b858a7e29325c1c5390a6629225c0cf630bb52dfe123826896fb130c2704b7b80521ae25b9c345068233f25b8c5b50b2b3d14123903a83fb410421841f583ea16540fe463f832e18fa5afc30305f237fa31fc0450c7e2d7a5b7c0f900e602e25b6c6450dd52dae31683a896d301fc0674b67805200625b2c4d116c717542d9409580f202525adc565049a05dc11c4b5984aa3d147a8861e96af11bc02780f096ab3d3c30d4b4f8ff209244b44b4d89821372220c4410e012d262478b478c5a1d625a2c6d10ea9)) (q (ReplayFast.packedGroup 6 0x47062278b9f11cd46fe227839108860ea43158b5b173e2bda8dec39108862d6c55c51bb856a13e28dcc45514fd38be0e48e2ea36f049c29551a78b123ada591c39516452efe26584f8972f17045df4b5b972e160c2648b5aa1c343848d351b585ee12327cbcf971f5946ce8d985770ade23428d9ca5f0ae222da8d8d19d1f162b9427d800f0c2246b28d7c3a51eb146b602a80eea3570e947ad51a9801e005c16051a7a34e11442238a58a34f296c2258a9ea34b46747c584f696c7132c5b15163a2c615bc2b888ba973f0e945cf51a3a34615bc2b888bca34729f42bb88eea307133c2669182a3432aec2b888d2a33f091c87742bb88de15e402582bb216946762d784cf15c9466e227844915d9465e0e48266a32b113c22489eea133080c8cb4fdb87462cca605cfdb181642648ca50938892424a09bc1372305465e7f990a9a2fa08e27edd19721523f6a8ccc4471551465e5498ab107f2288a7edca4507da2b4a744ce891fb632c28caca9d07e628aa8c7d18f05520af40eb81ed0286460a3a2cb6108e61d128c9c5b51779422e223848d211610ca8c8c2470db9463e23681d707aa07b48c6c3ad23170ebc7b75189865608f28c3d17d047546161fb88dea30745f400c9181817e2b9277ec3fd082228ba723c8e916c2237a245ce471dfa122c7254e47890e1214723517f9c923bec2448f02a2fb078c0f28018a2f7133c09c51798b86170448d5177822e03b28bac11701d542d685a8370a24b449410d5141a28215bc2b888c2a2e70e3451e50d7881a435a8b8c38d14a145be264858316b62e1a8b6caf90ae2239a8b5cb170ae224028b4d1690ade15c4462516991fe15dc54651678c1a17ba8b2c5470be9458e472857714e9458623b89e2a2bf0cac880515d8b460f2c2f74e2b9c56187286ac4f521aa13f28adc57111e145661d083cea2af11e47b35155849a451a8a9c15522a314ac1c28526a29f15e4853514d8af243d211ec44707221b841c4856108ea1cf45fd80b30b2e164c2b3901d02ee08f28a5c47707ea2d528a4c94b089624c2217c3a7085d451e2e981dd181b08e411d8ff3017e303233ec67d0d46099c136824d020a08e40788177008206828a2c44f088e2a928a1c4771f994506545857711f944fe2298451106144f637286591f3544ee13e833ca27319643725137961a15d447e513588a2111c53a485388a6111c42951338df64432898cf4f167d037e22980dea16311d4858512f88a2111c539512d84a640d2895c47521e144a62ea84d30b652c0657a84471601449e23c847515a521868938aed089a2182893c44708a6215a892cff30471447e2d685a3223d448e235804b05720dca572c189047d25464a88447129929ee53d844b15c9448640884471025447e0aa852e847b093411e511d816608fa7cacf951f59446e14683d4a2333d8c2ec51178b6a2ed288ac1870365437e2b690de9f7b3ef41344fbb84a63d14835872f09063eea889d11308a2114c417511394f6116442c511188be0eac887c02907a9443623a86e50eaa1cf4885cfc90e9702cc3a5510983923dc27f1c58315063f8c5c351078bf607742e985b2927324dc2238938a20b232422388caa207097c11c4b818ada2e04600510195063f8c87850ff8aea0e5287ec29521f730045e7cbcf0e1143e6224845514e543de14b8b32a1eb17ec7b550f38c9e1a8a878c5830b8a186a877c3a5166543b614b8b26a1d704f47b250e98802439e2de90e5848e2ef2871c247075143862248455089e29c286fc571113d43760bb86f2a1b711dc30d50d988aa0e22819c4c10b7e40ca848c23b1f5a0934848872e8e7f13f427b82bb0e7d435e0898b6aa12b18b430b86150b8e0e8c23b9094a1ab16bc7c550d38baa085a868c645209d420623b9080966716e459950cf849a4072829d0530de5433636b862f016102ae04586d70c5e02aa467c8b7119e15bc866506788c6419a33cc2890cf143361c485611505432e1f78401159943262b690c8950713242c1856291832a0c2ba857311812a0e47a8577150543262b8856f117d068e7b081a2a18f043433d50c584a609a2861cf630bbd43061d980c505a542fe1298936a17b130c2b690bb9ef6137285cc3fb14a510be23c842ea11f2c34528908f15bd42de2e38479203942d61ba8372a167042c40a508f8a7e423a858c477158542be084906aa15b11ac15c83d4959f102c1fc8acea12f093c83a506b84a641d20dcc5c103711d1637187449fab04141344c0f9faa3eb2379c56d0de522162e482530c391c8e23787310e721b3c3168722808f011c2c5858d0ace303c21a404787222214370906a804300840234137826e04a427b46fd8b7a100437e9096a0cb41943aa50ab8802101452050a9880a290a853c2ad17cd4296059823a8c63151c31850a38ba21492850c5831499427e2c18b02a13b160c55c509b88ea11dc548509987ea102c50f5097874a2fea84ac3c307c60b84246466f88f238ba336c66f0cd9424e1d28fa30de142467a790349f473e8c1e1508f88f23e72846c4751f39422e37086f4a11302147e750879f963eb2842c4c90b0615a2841c477091d269e12889a6a10340d45a38c42a0ff0e7420c84b2a0fb0b346df507b855a13ea83cc02906e541de1578372a0eb1c6c7a25073857641a60a484faa0cb2e444875063872a) (ReplayFast.packedGroup 6 0x27d209bc2190e8e22b415d8b090af20ab42a684f5099a04da456c7470583463c55791a3231e43842dc8a7f13fe23c412381c907223dc4370824d058246aa3a3c2190e8e0ab48a685790c4a22ae2a690d509ea13f405f84cd1edd22a6123811321a210a23a3d18f0e8e2afc3a38475074a16e4508890114422a3a3a3c219231e11d43a391b313be3d044698a6103920cac8e88bdd06fe2f5a3a3c1d721ae460c3a2c40303ae153423a844711561bdc246848f071604143a380b3173e1b9436887448e8f2ffc8d2474583ae15342fd9007051a46c427c81eb017e3dbc19383210bce0a1a37ec29115751bee23b8aca84331d1410c86252299124e37d87190eaa45ba205c23d173d0b060599044852311d422785bd08021bec3728755173e3f2411ec0b3049a411210cd18f04322abc10c91a3231e43843a282c1047a2c1c4fe8a7d148223bc8558291233d0b062dc8a3911c227bc2058aec847b16e410c91a3231e43843a28a43047a14c41608a81139222f42028746858314c41488b09080a400211ed18f0e8a075c8708219148616e48d182c1016608f454089c9117a102e2de840521c908f619582911816424a10cd18f21c21d140eb82190a62124c8d988cf047a234451389dd08162af211ec531047a1bf419589c314c622dc205c5b508161d1a37ec531157e102c2ef8b912219124e10c8531231e43843a281d70b72124c82c86fd15f6458c4f9874711c91bf682c847511561cc42ef8a531f622a32249c2190a62463c87087450dfa458c2dc88ad07fe124c4e38a7911761d1e1238bc489270ffc148838d0e8e2b2c2ef87310e6e1ce436785590c5a0f2418580a309251bf610c918f21c21d142dc853103ae11d437e83ff1f6222ac39885df22d222a2455c3a50d9e1b8c1e18b9f051a02cc8d848a9918a27441238aa48dfb14c437e8a1d136222a42de84010ae2091c38a46fd86561bf210cd18f21c21d140eb82c1016622bc8d988cf115611d452f88d1144e277455e838d048e16d42058218919f2aa44ea8a59119216d4123919c915708f445589c314c622dc2da840b21cd22ae23a832b071a302c845423d9366284c4558a2b0656091c2da823c915f463c3a288ae915b16e451f88ad21d226da457c1d7058202cc87088af15f2416423a8b9f0dc61bdc2469171151522be87081d7058202cc4578a7721c2075c16080b3115e28f4148838d0e8e2b22457c3a5228216e423a8b9f0dca18ac3718b910da20ea437b88af07fe2a8c1e1848d05ee177c54748af8dfa0cac4d8824711511bf637e8a548e8b1d140eb88af229a17a40f548afa31e233c55788cf15d6233c53f88cf231e2a7c05990e1115d233e3a2839f231e151c4678aa72282162423a8a2515764274530838d18223d048e84a25944e284c8af8a24919f463c54f80b321c2075c3a285470b7228ec8a088cf237928ee8c787450a8e438454f80b314b628ec4e38247117528ee8c787450a8e075c8708a9f016616e452d8a3b05220e343a391d6947728ec45689b7048e233a52dc1d714b62a8c5cf862b0eb244aa556c21d1f8d296e52d8b9e953f075c7c58f7f043a470a52dd14114a218ac3ac86e70ac245bc52647458e8a285615d91c7054e04de2bc813703ae08fc05f8f6f0e7d1d163a2918f21c228548d18a5b117a29c44e481d70b720e9412382c114ce0e440598a1988f21b842184a15a31e43843a28a15236622dc52c8a13138611d4206824708fe10740898c1517b528568c790e10e8a16e450c89c722c622ec50a824707fe0ea484a8a6494331d148c790e11432075c160847f083a02cc54f4aa582262f6a54fc3ff08ea2e7c79986e50dc61b4437b91b5200d28662dc88a9136228642b889b9848e11d41ca84030dee044c6214745a31e0cfc0eb82c1016611fc20e874513722a4c4658aad153e275c5118479074e0fec1238c151ed126e619f91a3231e43844578a3911c22ba44f78291080e091c5ad48af8b720cfc8d183a5115e0a44203909316660cac4fe824711dd22be52089b9145e22bc23c8a21848e3da23a2c33f231e075c16080b321c228845528a29071a10345b5874506562a625b5c40d2136422a552ca21231e0cfc8708aa3154a15bc2bb88b0954b463c19f90e103ae0b040598a21154616e405f91d3154a22c412389bc954b11d41d2833f21c246ac37286e30da21bdc23f8403083a023c1e2848f012e383a551c4751f6128868c781d7067e43848b18b6b13aa2a9451088c902260e34123840d09261bdc37a86ff0e2e3d3c322916f1546471485f826896d70cfc8b1918f21c23e3c5b550d7829607b25b5c5b9115a26dc2018247022645cc5b54f8f8b720cfc8b1918f21c20a441c683ff1f1e2d6c86b89f29f1f239c12389f48e8f0ffc3a38f8ea3af278c12388d496b716e40eb85fb07222ccc22183a1074607b40a591830b6617445628b5b11a93ec6148838d07fe3ec480351d58dca1b4480351d387221b845cf51d1a3122a9a895ca8b14ee44ac54451cfa35a473601380eea3970e9c2398f9aa33b28841c690d6858346745728f8b001e005c16084f8a3932fdc27a51c7857615e48c184f4a38b132c88385d1231e1e04306841d0bdd47067f991bf840608e28ded145075218ac55d8b9f15f1233e8a083a90c56233c8df91c0919f46f446788b7065623228e1c25f0475)))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c20184750f2e1e64227824d14ca02cc5cf886f0c561b8c14a87590dee1884083c48f091a16140838111041d29960ba81d71fb630444e84a278aea15b447f4a2183ae26de06189b6942705d455f49db851a0daa4e4c13b0de926de7c581ec925f24bc2ef495991921be44ea49578a8224ca4a5c5750ada234249fc177033924ce2ec892f9ec62eda48bc703208e2eda45fc5b70c560ea412389009173087c0f54873848e1a245bf486f944e27da37ac21f1efd156e55e89dd232223421a7c297052a286a11ec55b069d05d611e813702ea2bfa21ec24d0db505d611e8175160902f605e843d08f51b6e2e383a708f207f430f466f802646020baca250ada16dc11e81d702ea19bc23686f510de2cfc45c466f82ea075c512823d117e1b6c05981eb03da087409d89ff0cde238445e887311ae0cac23c843720822e2a337c247122e24bc8a4844b039219bc533492f848e15b42db8747071218ac22d8b7d051a0f541d08f5b125e10c248bc2470ada16dc5388917039219f47b882670c9e1a845be864d069a2fca437c8e1117a21bc465492f88f2299a45cd0e1048e22e237ac6f513ad05d60eb823d08de05d445fc23d124a22fc478492583ae2cfa45fc23d144a22fc4ff491784a6252a45fc8bf11eb2bac2248aae917f091c2b685b711730e447a7895315d62b4423c8b8a90ef02cc8ba486f91ae0fc450f46f593ca0fc437a417583da04ec55188f10ada27fc1238a430392150c01b81748df3091c88446f593de287c4e446db88da45d230bc0b301d50c2e2a1803706162f82160cb490c3d07960f28ae4847b04dc5128b5b11820b04897861708fe280c36d81d721621bd437c858d10de2b5411e8f9b03d608744ac486f8b1a17ec195910117f6301c315833d05120a2c3ac85b3220e2e2c2e889568df304dc5128b5b11820b04897861714061b6c858886f0deb075c53483a7047a3e6c59f89328db72b0c85881d702260fdc5ed848f0b1a1be432c8f9b03d608744a64617826e28941608a3b16b6280c12388bf117223d2160c13716b6230416086170b6e1bd423a8447022621bc12388b911b60e9c11e83f71f36123c36d88769173044c23a832b11ba21c622383f7171a3ce2437c11308ea111c5ed83f723122b7a37ac475088e044c45488b9074e08f41fb8f9b091e21bc36dcfb10de9185e16081d70b6e04dc5ad88c1144a185c22886db122e2cfc49f887102260fdc510491784a617245c5901d0eb2475c3168fc08db722a4046461794ca22ec23b824703d60874717892e858340040eb8475058227a41d3823d1f362cfc492423d8b8e11d436d86170dc61d645b0823d0c3d0b068008b5b03ae130c48b832b1fb60b0459f8926858311d409b8b5b118244040eb8a2503e217244db846d22ea02cc39e86e70c5615843ac85670582187a4dbc9b713b602cc2e889b0922f075c5098917167f08740f54a13938a0e9c23a81f11f36284c30b80b30eb22cfc8225001944a27d27edc403143d2d6e09b8c1516b53e3e04c8de4982b44dc2b8856d11ed2d6e60880b3144a04dc5ad90b114062bcc56b85c716c218ac3ac8b8b0c3e45544ad4b5b982202cc5128b5b011a229446e88e716c2111c08983f717192d6e2db8c110166289460a8f8f088e2f5c0eb8aa303d608745ad4fb1a262451a7c7c247072a0e443a986e11ed22e2c7c78b611eb2251c2c990cf228d3e3e564811307ee2f6a7b4c47508ee2b2260acc1513d627d41d38b610dca18ac32c87591f3640d48aa89269273113c49c408d88ea023260ac47522c1304623791748acb130c2b24c0b8b0623ea602c46301861d0c5ffc37f04c128962318a2497bb030c0eb91c297af113c2238aa696d7113c2238aa096b72b244738a3d129e0fcc0458113006e413c32a80ae960f280c4df89f5052a0e942a190fa936f26dc4ea4a278806289a551c46f153f105c59e48afa28a22ba52dc1510a1528fe350864d033928ee4f8824711c5289e8ea91ae8cab1944351417582ea195433e430b8e1217741854a25818645d2510c24717b5287e1958297200e424c36980b30ac2437411f4a1d88da0f5c0f6802905020b0a1ffc3ff21f9285614b8fda9183432446049b79232274c1d389b6936317ec572823f002626c2509c917138a26de239913d16c126c600b83b50269233e14b90fa915f2acc4ee88af11a122de55088c913aa22be2db88a8915710341fb8a1e826f04dc06181d71f163dfc455914d142a17a431248ad880e0fc451748ab826e075c061823f08c641bc8bb47478ae2438a382c5c10e090aee0e484291ee2190412682bb0339124e03e8090844f089c24642c1849a0aee0bb8712843344e479c4137858215e410c90a7057604dc582918f22b616f40eb8aaf1606102424942c185762bac15d8b0505820aee15d8219026e463c45588ad154e113c3a348ad8af2429c23a8291213a3d9c3aa8b911572103c29d8c04857704dc8c782bb11571bf457c42bba31e438409b82bb0e8f2a9c20085bd1f5a1cc439787390d9e1b643168ac9074611dc5d683e50e8b025c24742bba31e04dc0eb82910b7a2984195840f226504de09b8b05026e086415d82ad0af222ac58b42bb826e2c5c57c81d721ae08648c791830e8a2aea09bc13715d604dc10c82bb055a15e44558afc857704dc8c790e1154e16e48b188e71152) (ReplayFast.packedGroup 6 0x23664de89db14652346083862308323f0c372456593ba23444ed8a98886311e414a8fa3086107f60838c15115215944ac85bb0ba2174c37288d911ba302c0fe48d9874a16dc4f9829521de43ec123853514111b961d2862308d20e7483f88d908e2470c05980e506fe10c41b5896d0dc925660838c15115215941d28425136202cc4ac8a0b11ba229436d824d04a6451c43c4a0b884a16dc4f9829521de091c58349f3937e28d44edc247026d2566311846908320e7483f88d90bde0394298837f13b643ea4a8c62308323f422b2c5b71e8204dc54d41fd88f207f430d80b30ea6159411f41fd8b8e11e41d381fd0c352366311841917b122a60838469182a22a446c9147049a23344fa88e70c4616dc1238ac90b8e0e8c80e8b3308e20a5483f8a3c91b330545ee88d90ba22be44fa88e70b6e091c1ca83890ea615848b78af691b32f7460a8af917ba22a44fa88d911c70e8c56448d991ce091c5998295020e188c2db81ed027642f429885ef083228f2454c5b71152451c1268959119b041c19b847d1ea522a65ee8aa690eb21d4224844b14c521d6554845514f1188614a854317c1165655e8a0f151a091c87b458d9596285453c455b874a0e9c54e417588da0f4209bc4790c4104461fe8acc820f041c088813715fd04460838137022216342ad8af102ea2c3c0eb81ed1f1602cc3828ad48b1b04dc0ba810702222c3c5598a2105222bc2088c1d70b1a041c09b81110b2a17fc22388750ab62b0c2de83f51f5a1cc439787171e9e45bc81a8aef049a17546064875889e041c09b8b0116d62a5406185bd212116562c68107026e16542ad88750ae22364471808d0b7a0fd450548758b2a156c236858d0b6a041c09b9175016622a42078bb48b2b16340838137160226dc2ca8571119a236447183a30b7a02344f945958b6a2ed45678a3b048e0a4446641118b1a041c09b81110ab616543018951088e27c45208ac28b2b04442ad858d020e04dc0f68f8b016622a42ca90df0ae221d446c88e31277094c36d459583722b0c4f38a65128504462c68107026e2c040888603089e27647dd893a822304dc083858d022215c44668291136e238a088c137020e163458085b5136e2b3c57a85c31f5a2ef42ca872f147604444664b01a1960fd454a4af592760a444a64acf93b20a444f841b98b6a06e2454ca3b0e0a279c12388d88b1b041c0ba813703ae07b47c580c316022bd405988f90ae2281423a8247022622a40e4826d0b1a2db2532c4750b922e2c1298753203a1b8c2c68f58820f075c0834a4187ea3eea4fec44b14f91d1e2d691508cfb134481646598ada1d4c3aa87030cb22edc3a38b7c8c430e9c1d490b70c5609348528430820f041c53285bd0c422d6c47781ed1f16030c57489fd03da04ec2ba846d048e19f41f483d7159e0a3452082ab14fa15042258f7c8cfb091c2368fad172219f25d9d12900312e3636c8f4f074e11e41f2861f01123a7a5adca650ada130c437c5bd03da04ec4374621820e188458248cb818608ea310ca650b7a041c310840b0812232a310c62114c92d5623c89b896930a348ac4afb854a0f52551c017029929960ba8107161128fe2e3808b171628967df83e49427166c2184a0b874e27ce7d689b98e621cbc3718f4f221610c230bc61716c1255e2a088e48acb05dc38b8564929715b409e89568817130c2b6840a91d316f484348e5a18613723c3d03517661d523a3c2e507c5156e1d58c04820f1d1c083855b052226dc3c38af88e8f1d1c0f68f8b016623942de88e89273091c71748e982761c1447488db0a82103c499c56d126523a638284470b6e15d447488a913d123a62ba84c310dd23963a381ed08da3e2c061840f0b7a04ec47488e50ada255a474c5bd1f5a2e442ba88e913e6091c33ec1c90cf923a62ba88af8b7a255a437c5411ec91c161fa870488672df419587010dc210ca3a3c8af088e05d40f68a2703d616dc3a38a0f115223fa3a3c44702ea289c7c580c3016604ec2db84c30e8e137485e87010dc22d84437474788da19bc23a8447144e087c47487470226391c8c28b8c8e8f16dc123874706ae18ac327843116fa0e8488d48e98a6e282c2ea88b7811e27b436d824d224922be0f68f8b018605d457e487780521a72437c9ed048e237a3ccc9f7048e23a23c3c4010b7a15b42a089330d3304ec58d46218b7a15b42a090471265156e2ad894b026e22bc2ad894b020e16f409b86210d32111c88289d50226103c7d690d10e751a6620781f1129616f42da82210a8217645e287310e5e1ce438b8f4f0c5a1c4445b847516aa3f24247848d0b0a098c07a806b04b21e1c34c4621881e16f431085411e821c52310c603088e24e47dd89d48ab7041c0ba80c30476093431085410ab51886061823f02ee08ec12685bd0c421e5e23885411f39188623180c304de103c1949052881715048754107820e05d409b8b10820f05d40838b08841f28fc133411188ea113c7a786e108163eda083ca13089e075c0ba810711fe229c2018113144a23a423a8fdb091e231437b846f0dc621dc5cf4107889e05d451385b7144a041c50789b915f5041e0ba8a270b6e041c22788a8820f113c0eb8175144e1e643cb89f708ea100c7ed8111208a1c4c0598177173e21bc37386e3052a158437b81070ac904460eb817513ee)) (q (ReplayFast.packedGroup 6 0x290623889c094770944120861f16ea08ba519cbfd03da076400c4a2b82da05846474a27849e090483a48d991c62362510ccb51d6a059c7454a1f88da287679d83d0943307bc0f681d5043d28560278bc6941f09448174a0b9be6026465e48ab880622aa4f9ce7d0cba3272073c0e70c2524664b482551231278612982511225276e32b875493a711a4598421383c2084a4b6c96d1cfa05ac64e44bb88de12ea4e0c46304ad26f60e889b782a23e424d9c44b216d26c61d982d292db05a40b98c8e92b316d41f78bca929741947b348759296101c43a494b93a60fec4d948d991b22782471c409129522d620488e290eb0fc44da444380ce0fa443a88cd020e22d42b1844312b2019c0ee83e9020e40f42d18c0d15f20934847495980ce0fa443a8443116a041c2b181dd167e42e45704443916a110c083806707d211a41eb8957851a150445fc5bd1701110e083806707d222d42b18c1510ea07742348b3f03d607b481e83d70276168c2d683ad051a0ae42ab909916fa4544380839905ba3d3c221866d22de293a45ac067116a22bc45f48b580ce22fc45a89518b7a102a45fc875117e019a457c409115d252e1fe89d291c70ff454848bf87d2041c45f88db957e0fc457148d987e227b245fc6231f8922de2088409145122d620483fd118d22be1fe8a9887f326cc1fc89d2915322a420383f1146922a654e83fb145521d60eb81ed0f2f097c7c487128cdf37f462b82ed1bf1158e2348b3c8a6b05dc1948566894709ec16e44958986158a21ac535162907f622586da826f171c5c6406783ae04dc0f6813b020e11a42fd8c1503fa10d424a903d07ae168c1468029181a019c031824d094622bc3378b1305b616b42d18f548cdf3e142a086599d423b240b38ce48947184c2bf879710e912560eb813703d610d40fe8c1503da04ec083846908261ab42a085df11ca1cc425f84c309821c0c271828d07aa168c606820322a22c4a21ac8a9026d07f60eb813703da04ec0f5810708d217ec4548b3f03fa183421a8471092a126c2518387070640f41eb80f10b4616b41d6802900aa4264155852f1f0a19643368a52886b07f4083813703ae07b47c588a9167e030c059813b08d217ec58b88b5086a40f41eb83a10b460a3450e8b7d0e021c2c3708645073612d40828afd1eb6231482789d0886b075c0f68f8b018622a459f810703d63054059866f08d2104c25780f1004a053400b8129058608e41ea824d040e0e8457e843508962a3a21ac4350db60cac53748b583fa041c09b88a903ae2cfc0f581ed027611a445b903d07ae168c2d683ad051a00a4155909916fa3e148a8870b07320b7432284b50cda04144e0904f116922de0eb8107026e22a459f81ed1f16030c57e81fd0c1a07ac60a813b08d217ec255841322463e14031814d025204b411c824d040e16cc8a883cb0cb20da419484791fc62b7221ac8b7086907f60eb813703d622a40838b3f03da04ec23485fb0c2615fc0fe847107320e1c1c188bf207a0f5c1d68029055642642ab866d0a52196452948bf83fa075c09b81ed020e22a41c1838708e217ec23486130afe07ac59f813b0826127435680f100960d9c03183d50a522c5c32cc3a1162a295457185cb0cb243c245bc8bf116d07f62fd810708d204dc309857f10ea23640fe80f091b3075c09b88a9167e2c5c09b88a903ae07b47c5901f01ca07ac08384130d5a2cfc60a846911b642b415c85a30b5a0dac606832906fa0934101852b11b1236e0eb8107026e22a459f81ed1f16407c07281eb08261ab460a84690bf6018c0a68129025a08e412682070b6645441e5836b065223667f18b149153041c454862311a3075c45c48a983ae07b4337810708d217ec309857f115240f41eb83ad0572006409491029153075c0f58107082a087a43ac3d706c212ca3ccc3a511c51b960458dea826f075c09b46cd8892115453a458d8baa149a09bcc15026e26dc2c64675954e112c530458d8b1a19d42248af9065e239a33ac5b70cea1b3487388fc8d9b130c0f6813b12ad19d6506832f1149165609d830a8b1b2aec469832f8b7a252a09bc1d7026d07f6234861306ca12e209bc1fd11820cbc55f8a2110ea16342ad85b7026e287c2ca88fe826f231453789d1048e04da2c6c7990b190cbe08384690bf615fc59841fd83fa0cba1c7c5c7144a186a09bc449026d0cbe51385b7157e233457e8449142224044ed8ae28617087c0f441fd83fa0c2c2248abb0892277c4698a9b0b8e11e41d3832f14520e3c09e8658871f2a6c2e38b8b0c3e455449e432f820e2a6c1d384790c46106451f8fc512790c2e46681fd182a2be43018107119a188c2618aa7065e27d45648a3d0b8e0e8c14a830b228e09341cc838f097211c430f90470cb10e3e082904716fa19d4385430b820e2b2447389f50c46253c1298a3f08e20e3c25c838b06150e3e0828b7f0d421c0c0f6813b09c10cbe19785830aca2bda197c62308d241fc1c1838706fe0e7420c82df067e12043668f291e5a3c8c0368277071e0cbc4d486c68d9b188c234841920fe0e1c76545658ba22542218c47915bd07f64548c1503fa16dc08385650862174c37288fd0b6e236414a90ef048e2832218c5b70aca0e9421289b10166234436688b10862236a366c3a50b6e236414a90ef0786091c3668a1913d1) (ReplayFast.packedGroup 6 0x5cc6844c8b85da0bc468184991a092d9e1408b6698ff05c460e41bf8bae28620c0c1bf030131f60b38c1c978730747eb816d19e1294e5298ccb05da3c4a529c2e105ce336a502c41114a5269e4fc840113b1248668e8bc2921b269c502490b9216248412a89709217094c128890a90db38541298251121921ae435886d04aa21f2634ce4118da02846e7491f923e09544b74c318142029c0548d70985311bc1b44c2596e636e2510ca211b860d246814a2186960d0468042c780520b1a4b6c6c713520cc2484c90912da30a40b48c2492db05ac0b98d369213355c69e8c30906f25b45104005800a31a463d482184a2094c484465f8cbe208462581671b3920866cb81691871059664581651a5631f464581651a5631fa40fc81f106e101c410481f87f60fc440f490384a6240a0b2cc8b02de05c40b28c8c98fb05a463e40dd81ba2fca3e7c24704921f3a78dc2ed05c2333266eccdd05e63c6a7d0c17f034125662e0895887df0e8c1f783c484573d147d0822a931f1194209898ea0e7104c81e506f885241a63228b3c9b2f05ac0b98d96a0cb17e422e86129e2315f47b5435380860d4a71cce39013a37a26d4c0991b51397629882f31e2134ae0b5817302e23972691cd231a551cfe2bc873ea0b316940f44fed8af213d23a6c46b056e3fb43a650538ade11641ca5039a23230023fed039132e114c3fe5039889a111c3ff49efa242114c22689ee95d32ba40c390a889570eac1528b4109562c1a574c019018a461a4fed13513fa2ba2817c57b057a41a2267c4cf02821d32429c85310ba113457443338496114c1ca400b8666002a029c36300a51c6e2e1871a9557103c5554a5b8baa086a118c179046117362e68a5aa05b08ac0bb81aea04709047b85009827a34ba10bc21715ba023a802c13b1efd4006593904a9d0b061c11f46a9801e1aa2738c1d903d139962bd81470a592e662bd84f681cf039c1b3857b1731322e6458e6502ce058c7384e659cca05b47424ff1858e104c1614fcb805600b40188c58984317e46104f6788ea3d9a512c5c7144a187a709c02500a92ec61d38bb09a3b3f2c7098d1c9fb715e427e4fcb81b6347270ac97304aa248a347c22b049e1a3a6c3c46b07ad34b62dc84570729348669080d901a634b2690cd2101b63852695ccff1b2203546c34d1d9a56034c68e4e1381b2384a734ce690a7615045854e69962214dc58a4deb8a862c4269ec1671a79379673480a9013a37aa099c15d02b2082c0994de39bca31441788de28867112c2194fc3813e30ca7e0c32904ad3efe0068fbe9ae707441164d539ae6354a68cc03d007634627dfc01505853eee2bd84f490b7216c08988168917122c8bf4fb18fda054442d4fab8996151c27b4fa3825e055a0fdc1130216203a017c02d005e07ea7cac40908ae464a3c3c3f50f0d3e4622b808507913df62df85830c3519a6334861e9ef743341e446ef8492431223dc47b01763fc437747578aba1d5a7b1c5f91f553d560148b8c9ea7188c20c85ee9d3f0fbc74f87269e83461c03c8018974717245d18fb69e6f04cc0ad4f3384ee0b3a6b9c0a3013a35ca797c45f207119c62e38ba32069054e33881529c6f360c59e4ded88a20e52659cded1c6e32ca796c2e71e293ca67bd90249e4b113c2008f949e47026477ec09718f53b2e0e783429d4b074412781f69d3f1cc4745c6cf1d013a1e1588b3697cf0ac45f340df8492037a733c46720fd2f162318bc48977013c25d44958ada125272fc57d20e530062b68c008e9b15e43a649b188c626c259bc45f166d0db61be801e83c7078c11c40f98b8a408a079c0f301f10dae1b6861106d52d1e2db90fe891b12345a3861e9c8f16dc1ca4e4388960d5a717c1db03d537f609d84e28e371c6c2ed4df9962e15bc5474dab9b5632c404c8dea9ba73f2c2ef4d9388ea3eda580cf2119962c046724d8d899a0aa427a400180be000228fc51f0b6535f623884b69aab17542954a75857a29d20dcc451037134d61d583af019d2bb60f080ce8df7449c37d8aec988f3a1c0b18ca89823006405f9186981b11d44dc4c0b82962bc25b2c1d516c9301e0bc82c8880b08342d943f987f20fbc20289b491e746144794bd99b1a31b47218c3c86e70adc1b9497f85520eb41ea497d92fa265c225897e92fb111c228897c8337066c558845114c5066e22784551501066605f80ee8327064c7528d55033239ba0cbc24f0459064e0cb8193033635220cbcd35032e399a435c25304a221aa5e5c37904dd2f1606080ee936303044d84bbd825206325dbc1d703d52ed601b8cca971b09f400c4b7f96fe364c623809d1af92dfe5ba8dd318b92dd604b809918ed2db62c08b2096d7091c8cb4b5b8ae22a0a59fc5b517892cf6120825104d12c3e1209008960f0ce41b44b0185ca334257ac463076603045ff846305a6030400c4a0b941636ba578caa903d527862ea8a2b0b6524a64f089289207094448149a3934611dc4ca4aef8aee06924f9c113209d19764f98c810cba397a570c40f1df92b7610b8acf80fa16ca565cf2519d23cba55ec2eb060a32b2559cba509ed2aa60ec81db003129d61548a329457077c53a4681804e1a024f9ca2b13e529e679b8f050c323cca53ac1e10031299675d8cc102ce3a42529c409081e288a527c5bd200924a64bc82551251))) (q (q (ReplayFast.packedGroup 6 0x15d42b988c4a1c715d42b988c29f67171423a861e9eb33ecc134422f82ee08ba116c6910dc608b42cd8f589f4b3e9439e50e188022eba86dc25121a1435655d856f14c1424623a9090942711d45095075849e074483a8097174135de61f80a11aed43461349049a092243a509c0b5089a284a7dec2531f7900d6868803481b3036400050d184a209543f250cf822a12da6bec1051af9431e22990c6a19b114422c885ea197093c6b94f23821a2cf25c3cf4f170d36566ca8f231ba907862d781e123913c6678c8726a193256c862c56d12c1430e501856d141942de6548e7302da3ab260dcb09183621a20ffc1ff04b5424612888e89a6f16942d585b11a6d0f8e1d3847907c5421e2b9908697df17145f74fb9822642da78dc5c721b52ec61758f1a95eb112c5d8456380262bd2221c4d70885019e26b806681f7104c2b1400181f600027b1c46521213c3e2be8f629e1b069c7dc4afb88d62bea54fc46b153d399e3118e668e43117c3904d19807234625cfc59f0b4e16241c2852a972f16e45cb4add83c22b72467c56d119d0ffe22783fe95eb003457a4b7581362dd2583c461160d22a645b88a8947311245cf4a2d945a11dc51c4cf386fa0ddc1b7435b804e09f41ad82c294a733cc52982f105d20b8c6644cf399e63c3417e82f5199d3c367868303198933ce6798f0ea17f119420a8623096542f62338579073a0ab41b450b9a08e138a800c451052e100480050b7967a41246fe50b1849e424a855d0a5020d42a632b81f6a14f11dc6c150a58afa43d27bdc0851ef5426e23b82552039426604590989e4b174431e8fd90a590f961d185c10802113c7d68f250e621cbc36786d907de025c1f2509984aa07443384d83821a360a84ac4cb070e1492621c1130806310a09cc1550271424e0e885cea12310541e8508f89260f42743c4131d0d422e0848b3ca10f1154876472b8b721caa5dac2951769418e2da9062a10315f460445cd89821732372c3fd0dc918d622b80850c6a0fba83fc1091e9a3c668248b3c9b072e2c6c186ee99e733cc78c4f618bf20eac888869c9c732c542c18b169ba738e46544bef89922fba07ac0f701ea374a549c24b008611647b081a49447118c06191ac915b051c50c48ab915622b451183fb152541a60618ae4a0533e8c12f8712a02b096c7564fdf843a1afa7edc4ed0aa13f260f485a50be517de20a85f69a0713046814fb39f6607da7bac1d10e51198e33185cc9c2b0fac840448384a2445c39388e90e76120c8344dfd881e1c9a6fdc3f51fbd2ac61f58ab09bcb094481a4dcf88da03c21a7c34f14520a4c5304dc3855a3f6a509cfc90ea61a443718a1304591fd63fa87cd04821f2a3fac24704861fd26dcc24b04922272663c24b048a22421a2ccc9068a331a6d5cbdf1bf51cfe009801723521cfc1624bb3804a03ba5b2c1d516ca2eca6cec725028e322a6cbc147146535d60ed80909ae30a1c16e4d0b839e411a59ac1471237184453a86b3966a07b229fc6b30be114e61d983b11edd10d6507891a824b049421a853f0a722c2a21ac43516213426009800d02990a2e145833c9a0f052c58d4d05849e042438d44f9974a13e2681c297204934062d890d699ff132c2a491ba99fb0424134864508b210a260cc1091831177638485dd061133ee01b8cb499f3051458d472b88ae02143954a9da0522a74204840f15252aae2048aaa90e311cc4384a9da0522a745694ae7873a3dd254ed02908062a72562cac508ee2b9a67bcf6915d533d623a8b0295db07745764c3d9b5630f46ba80a718a530f6050809b187933ce52982f919a133c65c98214847b112c2b7832b047a2ec2634cde518d133be0ed8b1c8347092c2bb804308b2068a646c2ab1b0d322e2bd84fa96ab0e9c5aa443d847e08e4059843c96e711b45b94c7f87d22cb263ec1f907b63eda60ec25503a2022c1fe8ba09787094c5b54b8f8b4a168c6318b8583da0a346fe4b7388460f425a5c46d07a20c5c6314ab187460a5c22a83c2948f0aac2114a15848e2d1a4d4c00d235925b68888b1a8d8f04fc88a4697828a07b2291c0191e760a94631451f8afa041a242d19b23322ac220dc60f0c1a01441b842d58afa2852168c0690a3d09de30780f0824b291c5c28a5480cb049c5b3401b99ee006c242402b83ce2d9a00dccf700ca30740158b4b0036340c1ba8d01007e049467f827702e605b4684837b19e233e46858fd7171e3f641048201041606ec27f851319f633bc2d980ff202a404c16882d505be0bc41738d071a0a33f464585ed0835049600d83771a05006e67b8c1d191a33dc60e812519fe148c27f85151a1606ec0b68cf119f22e3c7ec820919f633bc30c80ff1a0e006c1bf8d008a472f0c67b41258a32049228fc1bb2029146e1708696824b0494695448598fa33ca03fc07f01020c42198c23b031d0c4628e85230b6504be28d851e824b005c1be838505ba0e0c6808d0b1a0e0cc4679812f19ea157c36383150622341460e8cfd16e61214139896d02491b1e0938cf118fe3422198c3831a0e0cc4684816b18390cc618a83111a0a307467e8b73090a09cc09286c702c626a467883310252157c67a4d5783be447c8944d3d8a0e0b42202c1e100fa1012347c2410d1d34de09a818e80cb019460e4d2b8a32056268ec46507a92b3e03d8ace991b) (ReplayFast.packedGroup 6 0xc962eb919b2346107c29882db064937f619e8dfca34b04645bf51a38baa04dc26585d715c2108c1128acf233f045c5bf51538996175429884f7177e182415e82a922a645528cec4cb057a45528cdc531026e46661bb919786f62e0a7f7c2bd0a623fba8c8cfe7003d463e2988bf70e4a13d28c4c10910b5461e1e585b2a30b0ff42048a94a307091c12487da952f10241fe8a969bdb227c121897092e7228412189728ea309343a84c218ae637b23fac7f518420914125887ca303005c008814c955714ec555517f87a20c5c1ea5173889620e28b4d07307aa117c23f4c038d2e300a796cf8b020e3cb28b0c5b30c160f428afc5f9075616ca8acc113181d455679d89e0a2930924829514585b20ed41884887848e221a84fcb93208941d60ea820503d537f600f8203200533de2d683d099e30774678823a984309243fa49978892113c4cb41378a8204da1f2c47707c92d9620783fd15a12a4e2bb8a92826f04dc56b8c210bae37ac4318a0320fe26940ee8635156a3d345278af3089a2d52527c413165923a60e48b768e570e8c3954189889a33da09bc5d71cd22b5c2e085d50a620ff47a6872f1e9e1b646fe8af308f204dc1f188e9149e427c0aa82cb049a16042fd81dd0a4a08ec11c85ad017e062467c8b649bfb280c7a6873b0c8a1cbc7a783fd1bfa3e0c12688e916d611c452288f69bfb17e450189a5213e09442388b6b136223dc0ea8dfd03d904de7a78479026e077484f4fa783ba3e9c11d4c2198422bfa7d3cb93043537ee0aa8d549843308456b8fa71bf626943978f4f1bca280a799c0c11e653e9e0ee8fa7047609343c34fa78166030c3828af29bfb051409f901c98432bfc4318453140609240868fa7156a103c2eb8625222e37f42b58739184218b45978af29f4f04341248085081e16f46fe8c0f0e7205cc7d3501d97be2d92800c2ab226d2c9623582ab16493f3e23b83f5149d3c661248d2c92cb26fc6f5892d12ca243c39d8645104a35f608486ee92cb25945ee8deb137e24b451e890f0e5e3d3c5c58479146908b631290aa816b091412a8d9308ea02d41168752945f19ec6be901c942709145094a2d84962d1a33bc46709791616516847508f228ba087d001207902f62e18409183a19dc6f88f1920ea03dc2c2810f1f9e02f2076c04f08de03b24b2c96514a935ce04581d104aa35cc2e74671811619c26b9c68717461a4423891451ae53cf623a8f3ca28f022c23c8ba2a28b02cc7974f6ba0020f426f9c6251ed52596496897b183a28d248ac25b1bd6155c10f8ece916322c4524490392062454481825512c906366f98cbd013a392209ac135031944f67df8ef2a27300a479d4f9b9f36166c2e7492fa00a24ba89bc3d51bea0ebc1d69135828a04fc00c4cd98a5607aa287cfbf16cd085e28a850f042d0d161a28cd906820d2c6165133819e03ba898c4230e81148e236804f01de02fc67c8b1b027e148a601c13f1e75292e23691090e8240f40148c029463292c1fe8a30836f093c08981b7212544ae0bc868ea2532e4c8ba5125812a45d2812cacf043540062d888b899fb03246848b1a97430924449c10904d920261248cfc8f9f15b452843358f9e2024125889281e7420422140bb827634ba039cb9506ea12ea038c1d12196093c5d080f304d201cc06b80bb00e20cd22c9cb330b26464a5e7c455052e40042c88593179e4092825d087209522c62ba856d1161448e0e781e8a243130c52841b38afa013c0d9511f8b863d42833c04f01dd3566089867a80b301640128b1a985735645964a4599f21d0a51bca45146d1d0e8338743030e2f7a2c6c1550b192b3e567808e868b0d146154be5828e15ec5f251198ae6390a88ac3a31ee937d66fa81eca21707b42d88c62a21307b42d883d09bbb059c6ee5105a20a07b2740c3f11d0144162d8903c9f1f117c5924da59f1e3692881cf99082a168c81e40db800a036c4844df58b620f52282cc4d013630da213cf0b1d26141477b400b884e002a1eec3dd1be943fe027857d036943f62bd89d2a00315cc8004f298ae613047944d59893a356287dc1d711952f565ea8c62922f15b448b50f782da32627b9c3dd1be53cb61d58f4a9e3b090c12287e097632ec466f8f2d1e3914ae2d785a50b5616c4001852a99ab00a436a4bb19ee62ec466a50f5810246b259cc54d0562105c2f7860d0c1e2ce23a0c46d07ad16862d085a3082e1d02877c457010a0fba876ce451bde027465a4af588f22bd26f5cdeb21d715042a28a489bd737ac52a4d25807200fc692485790ae11e44264cf7816a1b6a4fbc47919ed27b64f6847913ed43a60e48900956f16dc2dc8ab6a1cf00f401c803f1a8943962098f0388ca0f5a779cf3b07a9382612a897687bb0f741f083db1de10f7677983dd1e0536ae2fc85b317bf0ecc1d8801880ff0b6403f8018972f2f7c6d58d110696382241ac57d15cd20a62a08afe904f209c41a88291dc62e5a866ca030a82284284fc9a51e7e280a81fcaff08ee2b5a6d4cda9195140ae84f8b0494ff4334419845314fd3d462da903e9e670ecc0414df19e8a3d444424c3584b645f48e14b19853e2c1a522cae107ee2912543c03d0072350a3a4cc3516323cca06fc0df08a61d2251bcae1146e103456948f987b20f6c6f8436f86de40ac1b448c5918a2a1c2bb88f8918b)) (q (ReplayFast.packedGroup 6 0xcd62eb81371cd246dc41485bd066a14c4087821f237610247d6872f0db2471c0458fa9059633626f6c413219a1b92414c829236d3076433824b11f92966420824b11a520a62a088291eda1cbc36c91c723961ce43168685081e2bcc60e89a5237a296408390fb148a09342388f9a981f041c8d143ef93ce0fbc4ec4b65820e37b2536c859049227e2088c40f022126e61fe8a5684630744118453b889246aa0dcc137230606e21f3cad108a229b20dcce9f181e0f9c2368335037241448008c1483730cd41f389b91d3e2d948e38829232606e422391c905563e3c29d4e9f981e0f9c19a8dfd8562370e885918d18c526e61f38335026e175c08748b98186470a2c9c6e513d5043e209810e899b1f1c38887c287cf13348dd91c7081246dc7a2872f0db2170c2eb8e69026e14c41d1808b07ce0b2c29588b88a77150457944cd826e16f419a84cd229e14c44dc8e651dc63eb48c9873b0c8a14ec22a893d13be2f0c469453b926a230c5e189ce899b3a7c8a985c308120cd409b85310bae26e48c984550a760ab47f68dc3099a164a29dc53b1511303e6078dfd066a0ac48d7814302963cec8b981371e9a460c1f489b9232545ce22283d49e9b0ac41e94dfd981e26e419a85bd1bfa21048dc8409229e43e48c94dfd8b7a303c4dc8dfd1f2a3a7a6fecc0f13720cd48a78ee321f2445a4dcc3350a623d344dc8dfd028e370a7a6d14f1cca4502607ca59181e47148b983350b6a471c7a6873120a643ac8e4c5411509471e2a08ad6a38b46dc414840f1eda1ce42a0862d237b40fc7e650cd81220ebc81e4c0f8b7a175c8668a59237610247d68739010a042432980b102e6303a8ddc54115693fa63f888670fbe206c7f4880499ff052c67f51738a822c32875c413191929ce875845914e53b8e1fe8409153529662a08862904f3b8c4138459089a29628afc4471059297e52f883f08aa20c252fc45708b2297a413c6031dc645cc41350f9a2be43e28dcc53b10c9454e09b9152a36f04dc2a0895aa36b0ff44a3519ba33621042298aaea337113c22b885ea30717042e18946a2a714ec4af407192a627fc03889a0a1f3298422c884092e725cc12382411115297687c8a5d08962a826f6d1531bd933d64fc844f13b12b1667a8ac49f83460c7e08814a31f0df4190518ba3161f741238816a317092412588a083cb03140f2496f848625ba8c3cbd503d624c615982a115510f961f2896a8a8b1514229845912613d261f2880e90bb07640f647eda36e3d223f3c59709c115163f384510fd914b689f885c866b466c09b85d70a62151419a8e6512c90cd62a2852d026e175c4b2833508da461c4bf8592a30f14c453a8bbe8f3311b44bf910923160f4219ac5310a5a151409b85d712ca1e6419a8e179436116441243358a8a0cd470b85c3231e464c2a28e5d87fa28d270bc545230d1af62be86bc9067333c419844b10a9333e22c844d14ed1e662658798998b397470b8cc505ee333a55ecabd195e0bcc76a51b39dae0bcc65850eb90a2112c4174fc18496227a539c44d14e514b629890eb1cca14b42a28a288a5b43ac26585450a5a10244df918f026e3f0449688b3143611545b84fc18bae04dc2988fc10b27087c605452d8a8a43ac09b8531177e14b42bc91a9051a463c20491b30b2611542248a8b118624d44e78a77228a46d44c145938b262c6c8d151b58186075c57251b38cd6457c2c951a3a3460904123888ea34722941218976a33b21e41218910a31f29442b888b2a30f04dc496515f88ae115441951538482091c444514582f208aa877c361057d4256779846508453fbe275918695db2e4c576821a9f830a9c7f64e9f8a762ae26fec53b23452ace01280f09557132c8a84a979fae086a4dcc53b162615bc5444959855246723ccc2b71fd91cb60ee916e864b0c94557845114c10c9622791b8826f04dc192872d0f32263c8cd4799826e0c9439684650f3218240ea8b63075a0ebc7b791528f3304dc26585d50a6236347f784f522a228ac15b815522be37f48ce472d826e1cb43cc856b0af215ec29d8ab915b623ec5448959048e28223ccc72d2336075409b85310b7a14ec55c8adb152e3eb4398873b0d9e1914877886521ae2acc0a3814311f6463c00a8a0903922dac5bb824d182226aa39aca8308e23f02396c1d5064a04dc2eb85311cca1cd42b586090c1a18442bc8b6307421e64555815503da052c279853913720b2c8a2807f13523e2c3fa85bd1d3e2a6c55383fd08f21cb274fc4091dc6464a4dcc39b06411e6629885d508424664259838321291cd609b8e9f0a6214b40a58143099613d42ea914f03aa36ac1468e650b7a1cd45308a9b11a62a9c2bb83fd08f23d341d3844b2326090c4dc898c8e6b16f43cc84090e6a401c1e191ab88aa29da74fc5d5026e14c4296814303aa132c0a58dab09ea0a342a28a29147a28d42248e9ea2b309345b54aab8baa0b6c31e4325826e16d4192919b15560ac48d781470286052c2de8f3b0a762c0c5898b6511f615c47d687310666318c4324aab864a04dc5559159064a46ac8d9828d0a762ae474f8adaa36746bc09b51b18cd60e528d7c53109f145660a3853b160623ec2de8a090392091c8ac51ab8a762ae42278b02a3472c4c2b888faa337151429d8a4c864b04dc8cd91a3064a14c415882db0641) (ReplayFast.packedGroup 6 0x194c3988691103628b445288ef13fe3e542eb821f04e226fc01b89eb011602b405780d3176e08c44bb4271882643342c940d782123412017c13b1431002e0dc802f01ae02f400585d7043e09d4138854908423acc372829d83922372138c1b90bae087c06b80bd04ea09c42aa427581263ad46f781c901162372138c02f01ae02f40dc82710016175c10f82750ae207245b88eb31d6a0c6c75783c11b4109d646e88fb0a6a022c0a88017002a056c0488dd684e3175c10f8bb71f35035e017800b0bae087c0dc8535002e00542eb821f13d6024404585931bbe37bc210854918a6056c0b38dd6817b175c456800a80e3175c456402f8016175c10f802397aa0aa429a400b8046002c01780710372170c2ec87310d9e20544ec808508ae0fba017c00b004600bc0dc827100e33494431400b80e206e401185d7043e02f42e185d90e621c0c697813b1efe15b47a1911f2246002a05ec0710372170c2ec87310e0634bc09d856d0046175c10f89df10363dfc22b8f4320c501c601781b90b861764398870318020a34697813b0ada008c39786850d22175c10f80711efe3d0c88f80bd027a035c2be902d20e6201206bc0d7111d02f61468f8f106501c6232813d226e2292011c02300e20a7401784810372170c2ec87310e2e175c2668ab50f8209d446880bd134909d62eb821f19f5008e2eb821f0372461c2ab809319a9002e2e185d90e621c0c60085b509861ca413a8d2f00461c5c388872f0d0a0ee44c690b100150a760388a0284e3175c10f89e71bda3062038c1b90b86176439887031a5e04ec2eb821f03dd00ce1d08bc0805f175c0dc821f0e460464407807110b2391472085570a9e0c7418a831b05be13fc6368e3f1c7a38ec019851b04e21ac4216829b053a0cfc1db802e80e3175c10f85c30bb21cc4381856d1a5e04ec7bf80711e86466c88f40718bae087c2e185d90e621c0c697813b1efe15b41db85c30bb21cec32287310d223d0c88f893300e22012407ca030bae06e410f87230b86176439887030ada34bc09d8f7f13fe3d0c477881a8e47175c0dc8cf5138a170c2ec87310e061c8c08388891a5e04ec18581cf10f91c8e2eb81b919ea27142e185d9101e34dc2be804f0e7218b455a8aff0e46044c62183a5144e11c45798a45134934de2eb821f209a0c9459f8cfb84822edc4d2480f8bae06e42e185d90e621c5c381856d1a5e203c09d86f5064a2cfc12090cb2096260a67ac21f08da461c892855719ab32d461acdef013236b24e2c1b90bae087c4e28c1992ca155c67d49c58372175c10f85c3230e306460a8c3519ea271261ac5c30816229260cca030bae087c8c385c30bb21cc438b880f13be412c4e74bef82a22fba5b2c2a91551267e05f8c349133092460c48898372170c2ec873b0c8a041c5b28899111227cc4cf4b8d972a2e3416a4b0f83de33545ea49339e8a1cec322872f0d0a170c1278ea502c2099a440cd37035d21f67a2872f0d0a170c499856d10fa447c1dc813d110123be2298b3e8dbb1b744774a2d8ae222924e2c1b916ca3d424b3c241048e21fa0bec8950486259a017cf450e6241447d4400b9e8a1cbc34287310d22170c2da81d1161e08ac0be8f75005e01dc0054899a28a093c36e88ea901f15b449984c320721f8e09d828d03651b9604986e48d1b092412087e28667437c44c880f13ce220c1998a2d20a6279422689c508261a344f1482ba2be20aa692c249215d341640d811310bd31f65fe8d9d191616bc34b4c2b8af6363427e82bd1b2d216642c8109216627e24b2c5d712c906de12081b6973730ac5cd4bcf88022f3a079c46f01e50f8e2e383e2895711742554a7594ea370a2c6c4d30b19266e231899a981711b488445a18a9a16822b1c0150ac52bee01d8d24956f16d455b4975875a2bea4b4c5c718f91c8e227872288f7090468240fd81fa11ea48bc5471e491cfe007873e8957183425548cf88aa233a1ffc56d07fd14d660581ee836706cc29a84ba90b320540898858920f38bc04847d58faa0ff4441c8990496203a43ec9070bb21cbc3428731233a1fd42da90391266130c146813b2216220c43e824312d2245c4b5487d8b6a220444c911510f9220e3fa890720720a34499813b2216130c2ec872f0d0a1cc48ce85b5048e09044408883122f0e8c76589169147446c451824312e9446e123824111191f56123824907fa1f5287ad0f51016092c44a50f5848e09243e849078b82170c8bc8241120d42b68568975048a2062865c98d0482277a856c2490482200a84bc29f15cd424e77a8cc105ce3baa53dd12f14f501c6229844d08b201c21dcc5b509862e041dc8342a0e7094c60c4fed924e24441288c189f5b254c227893c9f2b277c7ca881a9f53280c55a8f1910c53e6e4ef893d1576234c8a2898c94fb442c49881ec931304ec88d84e2930f3d2c8e147e98fd2115c22487ea8fd324dc22687e8912f16c457d90ad1551220644b88812162231a4a1c987088e26222a2c1b9051a0aac4a185452226170c5c0852da27e14b422c8a7c9edb0acc7a6cf3b20e53a7e0dc9062928716d41ab8f510c9e16442e085c309b6250a06bd1452196093c84b80d721261f525f2c8d30486263219ac61102863bca0dcc335026e14c42eb821f17ca06e409b8cd98bae087c5db91a29053184430490f50b65))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc24dcc901049621a2204c40913710c8e16c82810645289e14b8abe944315d45884a1787fa103c53349f783de051457849e99b5237a24dec5571379279678e8cc7100d24be27885528fab3c9c3ea8cec910f24bc44349d98a7a2c524e4cb1d028e16bc5cc49c78496010c57749c39df60be477448e5994a05a464c43019cae0bb472a42fb9b2a028c04e8d7e85eb0bd4472830705f60c0466447fb96023c847da87fa937b37ac0c140d99d9238a47558f051b8e03646b6496f92de3182337c9bd0cdd036e06d865e937b26f46388097138d03566918c1f05ce348400d89c301aa36124dec099137a270a4e3cc41188927165108c251b6d270e6c782e71b2126f6051809d1af20b9c6bd42f591ca26f417e82f519bd26f666683031e2926d600a82c4933f382c5af8c5c8d53264415f86a9181644e41e848e591ca267c17b82f919c9267e66d82ff1e552646236846f057d263e125906292ff056c0b24977895a208a4b7ce0d05f238024a2c25503a2451a407cc4b1dfa3182337c66f101e316c62c47238e4628da49fd0a114a11c8e5708722920f241c5ec4933992a0b8c649492f925e325c17e8e96925f0c0c17a8c9291df409c84f48419cb6210467248e59e2e3c4c1828cca91c7238c75f8c8902ce39ba471ce8321ee398a45dc8bb02ce369245dcd9b01323762444c1a7047d221e64c8e9905f23a7243ec4f1109d20f641e8c98909f2a8c16248479c22339404c8dc690830274708483d9d320b9c74d483b83ae36aa413c2870031208e6628bb0901f0be41738e028fff00a40f747fb9e423e4a3fcc3e905fa0bc436f816d1cf51fb61bc84b68fc716b42d187ec8fab0bb479846b38d661f5418282f719551f5665a82f91da51c5655e87148e4710341fd8ad28e370adc1cf4715996a3b741768ed88dcb3da437246f5a13a160c1f68ada896b0e1c1bd84b48dcb27dc56843358562152467f8be7066a2efa359cedd195e0bfc76846b1806e3b0a33acaa7089a210229dc53b0ce9133e267874c8d1b11442258459109d133e15b846b0af242d40128ef3099e0142329c3fd14d118fe31f845908961f5a31fc7d1089a22ea28dc51b138e113440545df889a112c41645d98bfe2a0c87883291481170e5968a471f1d0b5687f8bf9172a0b54094802904fa3d54608900e87eb17041fa87148b2b051c2be81ed0b2a16bc82b4595828e07b451985af1cbd164e803828d0d6515162618b810fc634ba28dc45908962042115c22b0482221a26dc5ff104d11ee608899f003110b61be831e87f304fc51943ef8986136c5a4834286672cd40a38c7d163a25fc15e8aa8846343947b6813f220908ae4b7889c83032fdc645403387562ffc797400b801600cc0c083fd12890606005840907fa00cc2e181b90bae27a454c85db0e7619140c08d7d109106061f481808067002c8da8033045507e615b8d86829f0fa43cc403380160ff42088a35001607e41fe840f006608c40dc814f131e170c1f481b911ae2b844c882470ae20ac40838f51166e21142268ac08463002c1fe89ea8067002c20883fd15ae25942eb82310b8606e401942318bae002c1f481810b8606e411885db0e62103c1fe81f900160fa446b8ae1022221143ea8571142a11342a28b37158108c6005841107fa07e42e183e90372175c2da85db0e62060419989b483f307e40a383ef0016102411885c30372175c2ed873107f2053c37a85c30bb61cec3228d7d0ff10fe600585d70b6a20341fc842d20a6270c156821f0c7d10b60a3842c83f306e4005847b029e170c2ed873b0c8a0fbc20482311afa06e42eb883d03f21fe223dc3ef11c6002a216c6f5169d0fbe1f7800b07d210b40a39104885b170c0dc842d0bb61cec3228d7d08f500ce2b684c300663d940e7859488f7170c0dc842d0016053c1fe82310372175c42387fb03f315b40fc442d801610441fe842d078226d2216c00b082225941f7800b07fa170c0dc89e70ada00cc0e881b90bae25ac0fc89e687df002c207840904620fbc4eb8409081e20ec12481090372094c38d43ef8016103c20883fd0462170c1f481b90b6a0fbc0a785db0e6210b40a3874d0782285c8a48822885b170c2ed873b0c8a10b46be8822885b170c21685db0e6216d44229053191a299a216c5d70c02092453681f90ffd0fbe005840f07fa27921e0c147056231f2118c5d700160fa40c0822b9dc6002a0fcc4c313923d920c0c46d1ed5053e2e185db0e5e1a1412081d1049e07e404f871a8067176c39885b509862e04394828d0065002e00589610372170c2ec873b0c8a002c118814f04a62dac47e414f8016175c10f823103222edc0dc85c30bb21cbc34289ad1d4a08ac4de8df1029e0602153c579054e2c1a13ac023161d08c6506800b8462002c2eb821f037209d42ef873b0c8a21e40e4904f193a028c6d043b79efe0c6e389813b127d08c62eb88ad037209d4118800b0bae087c864831b0fe2256c26188e5200a3fb218dc60104921a3449787ee84eb002c49342318bae22b40dc800b0bae087c864823112b6177c39887170e06130c4728c0102760a340d98935210e24f2118c5d7230e306205ec10b1139002e00581b90b86176439d86450e621a442eb821f017a08c45db81b91fd2042423d904f111d09c63df87070ecd08c600580bd0cd606e42e185d90e72) (ReplayFast.packedGroup 6 0x397e74981691d79261e59c879709f1246e29f8dab19f5011648d814b028601140f3821f1cbe39bc1bb87fb0bca139c2d98dab130e096c7364e6f85ea294c2f28d709cbf162459c891b127e397c3cb825b12063c2c75e81731985397e0f381430296415410f85e509ce16cc6d58cfb04b6240c75e8cc302ce3a4a48dcb1b1236096c72f83771cc639b651b803510da241421a82cd010a101c6df4e638b12096c49f89031d7a39e40b68cc28327064c4354e5f843e2c6c27e81ed0b5e076c09884fb0122184472f8e6111564692730c4b30706294a72fc58904b624fc4818ebd1cf205847494de39e6e059227ec60d0bd213f264ac5791eb9246e48d83d6903f3254736450596fe21d4618881f0212141261dcc3b0136378a002cc6b05f6197c002817302d2025c6274a718ba629c2090c3870241397609b8b209cb7151c2f84e57839223da72ac37b0641392e0c381389c83162405b4baf8b5a40bc79d4b2f965e3ebc5d74e3f8ba6188c2f84e3d87060df416e828504ad38462e98e1095970e7485e82ad231d2aa65548aca9c773f344344b0786722c1a516ca2d141938be734854f1a4238ba583c3b1160e11841bc82569c5f162471c8ecc984316dc6104e299612113c55f4e118c464182706c9ff089e277a220c4410a15382e009800d002a455420e4e038cf20cf2700c46d239a318a6ffc2b318c52c8e5848451151d2bc62c18b22948f16dc22a8af08097012c1b542b9943e0ae41eb482b8d6e0b0c1e9468d804a01422efc68d1056177c52349d5a32a27526f8c5f92039078e0c381e2855f16ac788404d809a0abc41a4ded88de012c83c49d788de012c83b49d593aa111c4eb4de985561d0218ac52f062a149a69ac46f01d634d48054ddf8b5a34726e8c319063a0f3a520c5751481373677a85071d2136de19490dc970f2fa446e485f970e111c226885e970f2bac22988548faf1f5c223844d0fb11f5e47084530fad034e8708a3901a62cba55ec28d157925a65a68b870e011a167a7868512d10f1e14b83c69b6316d43444daf851a3e3a6d4c04317e5369609b906298fb11642c845cd8a6e173259ac463166920ae346882a8067117c01943f9801e0fe209cc4d30271177e22385de9673051c63e45a18b422ce26d0c5b11e59085e2ea821681bf092406f4cfd8b8e426a065ccfd01951cae1f8872a890709042414a4ba0ea024a0f0c7991495077e0ef81e09b3b005451945918b223d426cdc29709c50e4e0dd83929b2f17e41d589e094af112c52b47ed8fda12f2643ce61192a321a6cac46d001a44ca09cc1df027136468b88b049b1f12b47224d8d882239726c5c43512060b344364d87973a06ba4c6c8d311d226326c2c8e9118535fe5ce91be9afb43e48a090629af70fdc8a14c478b6e2c42426cc471ce502d64268995016a25226bcc16b1d0535b60f68cd71ec1354e6848d37a26600945804d2591e2113c46948f38502135240ec81d11e50b1e14082c6992b39847c38c949a4709248634d21a1d22842107c247041d33ee7a58ae499eb075c67e823e89ab3de426a4ce9976646b2670d13705660a8466ec3f90031336e6848bfc99af29d401187991b86079c7f74cd595b605444a34cc98882416a163c2c703d9331e5448573161530ae0a383c10aaa30aa662c5491cc932be74481e711c5325e2d6853909f5290609e8a409927056c82a8e70908b103c4224c598ae62982578c2971e51235e34b8af0908b0ff4422481d881e0ff446b480798b244ca122c807103a09144bc4c8b962e15b45884b5f8cf20dc220dcb5f0835065e4d089ff032e254a644c46517611a0e2db8682944f289c5474c7186ee1fea4bbc46512ee0f5a636c099012637fa403c2490482201a635cd531b1631ac04c8dcc98b7433c1bc8bb098970a047ff47d18aea1f42518c5d7082228c2622c113188916462c88a408a17130428546758cea115c22488549193312c22b844d119110b6216836898b3009c5804c53930611544c64c4b8fa611243eb4bd79342113c4c648f597ae23d2622c1090fb1247e452857514052086410891e988331bc04c8dd0984b15cc2ba8894983f09441298910983311545424c11812a470a5cbc04f053e20d24e2c9c50152027c62a49c598de02846e84345938a0d1404c8b9691b73b8c46d4bff99823bac17c8efe97cf37dc04b8e4c94431a0424f86e8901f2884480474787a2168c3a342fb85f6203a5eaccc11c9a028c6d94b71814636ba453caef114d0bfe2c28b7085cb424c1728cb705e63b92172c2ff05ca32e25d8c11509792dc66d88e4b014632fa5afc679003128de5b88b5f146d2dc67728cb705e23ba25b2c2bd16c92d7e17e82e319712d262ba87de966b2f7c1694b0f85fe0c147734b0180aa44ca577c243048e25e2507cabf08922bf2453c8910482229a4b5cf0b1dee0bcc6614503a13a2aea280c5030a023a324b3c903127e3c1a339c5f90ce524665088241135d1bd648c8b1082fb259c0be461d8b9218748548754886b10d412a8a0f12d50fb637a8abb07da2b7a174caef05d20c0c66b4aef99c20bc478f4aa99552337255ec4c109bd2aa61828ce919a52a8e6608eff05da3bd248cc573151d241648c825104a6241254cc45d218129c631185f294db3bec65e82ed1de1291e2298a709387270c65e4a418b6e42ea51bccbd05ce)) (q (ReplayFast.packedGroup 6 0x30ea09ac9d304be1c4c0d4857f0262110c49582531375036e06d88ab026a024c374413584b604d44858bb5120904d64e18377146d036e049846904b61ba4730837701b5035610f80350ba207b42d885af026a03520c9cbff161e32ec17b8cb682e3242c48280370a860a54666416f963607b409a81ff1636240c0abc1571cee3aec0b68cc082af05bc64f81711cd504d602281ed03b602442d88b1b043e00d42e885e90bda055c4c886a90c260abc1b381350326240c0ff813082af087c2f680350a6207b40ed80911636055c28c82ff1156133c1bb81ff110e267c4e181f31042242c21a890507460ffc4b042ff808a087c2f485ed02ae0ddc23484d482af087c2f681ed03b6024458d86e903fe036e51b890b120a036c14a8ccb18da36ea02bc5d11fb24542022c04500ae087c2f681151fb2024c00240d58006454202bc21f008a17b40f681d902ae0592029c5d109f22aac39f8156808b087c01a85d100ae079c02285ef0c1e014c3a380d507a2049c01487e3075e209a029c21f006a174402285ef0c46183c306805703ce014c17f8b7b057331c417a405383ce17444e48631122e052c364837d06ee0dba022c21f006a151c15c811909d22cb402280530122124c00680151055014e5bf83fb081a2b42022c05311de0112274c2b909d10bfe455811905fe23bc28242b9843e17a401a854700ae0ae47b18f03075a1194014861305860d846444365853a27aa107c1c9041d0ba682788b28573024c1744057843e00d42e880570bde183c31181ed023216c40ed83d10122141202bc057023207b40ed80910a0a046458d8b2d0572014a02bc21f03da2c6c0ed80910b6217a401a85470ba207fc40f8679026a015c308857f17620d940c9405783b6024458d861308ce015c0c9481f9636316c30888808327096c06d819302611ba612d8679920604c20b7c16f02e6320a287ce331bc2027464f44d5870612ca267c90304b63ae473a816d197908a63fc881f05c6328201ac0350bf6096c00f832900ea362c114404582320112173ce4f1ca60b9c63b40539206096c02942ff8232240c12d8e4916e232f2172c30505d632e215ccb7f01b7096c06d83fb086904c650580db9aee029c04d8c5480a7046423f82fe806b00d410f82e500a6036c098815b83ce00a409f815b0bd6179c788850e82b7264435482b91e22178c35c4131805241542a8821f1a12213c0a6809109fa04b4267405385ca00d42a8821f0262079c0ad80530bd6179c6b8882309aa0d2e4e984ad069606b437444d5883a0e7c855901f1a690d2e4e984ad0dd20d94709415b81260b9401a813102b616140f39055043e13542f585e7083a3c441a5458588da44da1a5d05509aa051409f855113a611a40d6893f0b1203c448484ad0b0a240c12d8a1b1dda0d2c780458588f619e429f44d58aa213f20adc03505ca04c40f390550aa2087c684815b012213f42f381170aa2415488184d51206096c532893f0b12397a26ad1811a1222e41da84d48a7f0d1450d44fd8cbe13dc27e809b014e31440b48c4e89fb22ec47244f7908e026c0538c60826315440f6813102c9133e2f585e7079614fa1f6c6231ebd0e6600689b4808b11fc2c2804482b74154684809102b50b9601a80db0126415408a815b8aa20012073c53d0a862c2a06dc03502ba15440b240d587a60f5c2d1860f0bdd014e6388e6e808b2dfc6188c78806b011410f803500a617b42f585e71fee335c8d48f8d02b600ac0b24053806a1e64022821f00a6051c2bd89c921fa33bc2f488ab012206d40738b7e80a700d43cc80450946087c02980d509e6274c08388ab01b619b4340839f022e406206acba503da13dc2d2916680a71e6410f8fdb09e2274c0f688ab026232ba01ac045006a087c2f585e70bda014c20e84cf0296079c64a86c880a72d941e58fef1bc500d602284a3006a2c740a3857b0666075c0da805305ca398a01ac0450946087c06a839920aa050c27884f303ce00d43cb80db0cda0fb41af8b3109d30464049850487db3e341cf8091093e141206dc25b0b12259a01ac589094622ac3118c9520ca2cc42f78f8d17e2450422285bb09d21fd412d84fd0cda0fb424f896b01b600d227ec25b0b1224fc4818bf50e9d13a60648ae4899f1cfc4bf4399808a087c06a839902ba238a1ccc4a31636398c17288ab07323e3404882e9822a1412172c25b05ca29b401a886d120a10d4042907c85cb16241f682e881ab16242518b65056e2cb40f684f122060e7c23f866d127e16146758dc9014e3cd2022c21f167201146e180d50bda17ac2f3841d09f23fdc4e984690296050c0f384e9105236ac3cb8d3681ab01146e18b39043e162406a82e506ee133c31185e9020e22ac3fd825b12cd133e2c48b391fee0e7c70989d309de1fec12f8375127e1e5c4818a1b1dda35741a48ef885cb079c2c4821f1cde24fc59c879704b6240c7838db5014e330a06acb39008a370c10f8b1b09fa2e940f6825b1fee13ec0ed86110122398c06a8377146e21b44828435059a101c6688dbf0132381206ac0d514a6398a06ac2dd1c7a00445804045843e01142f685eb0bce13e40f38d7109f2050c0a58b39130e208c02884cf083a129425684e90a7e36ac48d8f4b04b6035401a82e4899f1054267839e930f24fc2c484f920aa261c12d89031e16) (ReplayFast.packedGroup 6 0x17fc39a8f7c8957174421044938ba217ba21fccf903ae02fc0cc88891b3910e65e89022883b042c20e441b8b92095479e440b88e6111c1d48bdb0c56041430b43dd84a2083a1a7c4f1057d01160228f72860b334472980a31b7d033658080cc85d70f2c162416b82d60c1417982eb18e90c16728830518e50ba6212847e84ef0064140841a839710e423f416d8ba24592025c04b14aa06e40b689be838f05dc2b4416d809629540b681c7037e012c52a8071049a09444bd8253125a07747c48238838f05b40258a55121e1cec322804b14aa2dac03888b282db09dc0258a55121e1cec322872f1e9e1cc438187a30f4229244b2855705d225ec5bb90db1e7e09440e381cb01ee3974325843f069e161c697813b02da1afc0b2820319810d3e27f893e85d3012c52a8a4904ee16f427c906305d222cc2058a5085d3012c52a83dd104a25940ea8a49121e1cc438185bd069e093446582e8869f012c52a83dd104a292448787310e0616f47ce8471148a0ba65288a3d170234bc224828d0276442c514427785d2012c52a890f0e620f7441286010c0613a4123897b116617ec0388a49092628a445b8b27051a0d3c5ca8f5f009e12c413b449383ae0f74412804b14aa2e6c51a8b5514790ba60258a55121e1cc438183dd104a290c31282e90c0213a4123897b1166075c8558071143629245e78a29170a44c2174c04b14aa243c398849314861cec322804b14aa01c408982e88927012c3128a4314aa0f744128a491842286c0798fb912f50f760258a55137e09241ee8a4308a612ac2499062895726fc1ee8a43021a012c52a8249026e24b46c1906b08ea0fa45028b2d14790f760258a5503720f740258a55137e0924068890f20c61cec2228457089a385c3228a29147a28d46c6907f021222644bd82e9049a42044b684ab15d10f761ee8493892613e63e78a488927012c52a89bf121e1cec322807102120ba21eec04b03722952025c04b09262ab444b802703d5012e514804b14860f744df811309f1124e0258a43137e044c50d8451092629242b983dd0b6e19ec274816f12f513e670a8a3482df2ab40138bb6809726fc0b7882509262924124804b082a28a451a87cf0e55012e311804b1f8a24b2025c16f104a092431181091f7a11c40258465219d012e0b7882504920f7408482690d4207c42498a491452012c78c857311620fb450d416f8c460f742498a4908d205bc079897b155a24b40e884e9146a26fc27c85058116173c5d1865708e21a8c7ea84b689f3124c524862302de03cc4bd8aad125a28d40e885c907ba16dc20a8a290b9e0e8c34391210e5113a612089be82df28d40b7897b155a24b40e889bf0482124c5248a1b0ae60f742db89b3147a13a4514834f08aa0e8c1c88685166513a66b9897a82df05bc26ac41503c105be2498a49143628a41a78455145228d42fd849314923a0452886d308b62df409d8fdf02de3dfa1eec3dd125a094c4df44d1874e11e436243dd849a0f744bd821d0ba633c2267c5d11cb5124e1b789bf155a24b42498f7f2052051c45981c9106e39f42a381511499124e556825b137e2ab4496825306de3ab40e488b3028e15ec7d58c93109907de2e481f713b63eda20ec403165d0ffe71b8de487bb09444df438f8b0615b44b4436f843a009a1b0c1dd1afe3e9a1a6ce5714050d2e0e488e68603309c6a182ed1a8d05260a48141003105ae1808c7a82d32994099c13302e605ac73f4133993e05a4648412f826604bc28a82010a550bfe42d9189021627ea06bcd050216035c4ff42f78a8e2e62157c8eb021a227a119c46d165a05d43a083af100d00261c0800883ff04dc2c8409f813e028463d41ad820e2ef20d2c3eb08ee113c1d18f1b071e1d4c3ac86cf0c5a1d145d6418d8b7243620b8c5b70aee1c0c326839517c20d340d2415b974a15e483d41358a6e1304286412d804a1aac0a6412184662da206dcb7f1862036c5ba80a51899036e6188fc3186d035646981c913bd015e4e2818c80a70fc421a404591f20f7201ac4d5063d009e10f8035004e17ec2d3825b003e0df402285ed0702428a022c0270bf6096c2d585a70b52087c01a85d122c20112025c5fb04b6011603a82251206101c4824027843e00d42e88045004e335c265854700ae151c0294027843e011401a804b01aa036c58d802681b703542e880db0052056c0a68063025a454206dcc630b5a015a013c1ed22162ff40ec852b04f60e0c00c837d0e42009c6ca40d588da17442f485ed0c26302c0ba8cf70e822cb40f383ad075e00a4161806506c20d9c89990ab024242fa025c21f008a00d42e880d503ce2dec06d804b1fb2454426984d108f633e43cb404b843e00d42e880d503ce2dec06d8045009610742f782b90c1e4494374404b84b6087c01a85d101aa079c5bd80db008a188c2f780570696024c02581710325012e48185d10c4617bc1a589d30b5a096c09a81ad03fe0fb41be804b0d3907fe48189d30b5a11a412d85d1035a0fb434e8ab3093a07fc64f8c5519720abc65f41ff82e6368c04c8de0835b13442bf8145035a19f45e2833d0a7d04d66fb8cc1013236ca06dc21f0bda17a406a804501b623bc09a88ab233d04d64e98469026a398412f83770e2606a41bc803703fe329462e8ce319a20abe1f0836483ff00dc43a83fb053a))) (q (q (ReplayFast.packedGroup 6 0x68e02f81910346091c121824b03fe26841f28be48497204c7a4880c83ff064408341a3801604dc03b857520c5017e09e80d10322135c0df824b0aea002c09b859120664604487845300ee15d4398873b0e06191426e84bf00be27bc0d189fa80bf017c82741a3a222365a0b8c1bf0276068c0058573026e09b40b8824b18f905c613681bf0276068c005813703fe204c12381c90d0a05c439841ff837e04ec2b99033001604dc0ea8451179e07fc52c87f5048e462c2de86850baa406c7b08597181a2042136c1bf0276068c00581370bae15cc819826d0fb21f742de868508a22f3c2ea8f510e7229643168f61017a023440e848e84db002c2b981bf027611640ff8db904921a1439c862d1af6220a0d1c33f1f82444c0d187db113e0abc1a6833f0b6a09b435088c10729068e2bb833f22263f040df813b0b6a10a41ca86450e6210240218a930346103c0e489a7222d103e0df8b5d2222018c1d591811f1e14cc4844409902a2f0c34287ee834716d454981a302ee33d40e489f113f225c4509868512150ff61ce867687df00648be8e848193032400c40a9824a154c0c1409f9082027c054412b991637e42ca916a8193032409542fd9f4606ba054cc6101523752113c4f116f5070e074809501b506ce41e893305fa0bc474a415f85ba005c0af4111932609444f340fb81f60fa40dc85d71dc6070c0d9822702221e640388845103a15c44c7422787d23b8c11381bf08ca050c0a58a1c844f070c1fe8ad68387053c0d9c3fd15bd053e261856d0016075443740fb9dc631fc07d83ef029e112c0d983e9044e0ff453589570e8103ee0e18227036603ec6c643ef83660fa40e1822707de03ec3cc8a3087df06cc1f482270f32053c2258652829f053c1f481b90b7a176c39887030e5e06cc22285b508120fbc6858d2e88130ff4563414f8366089c0a783fd158506ce45a844b081206cc0e1844507d2175c8c288a90af20ab421641b3915e06e40d983bd117d06ce0d983fd14ae2a420d9c4c3044e17fc0dc840f153617042ed85871eca1cc4146813b0e2e06ca207c40f12a2231a207c1b90b82176c39887032012234a113c3fd044e212c2268ac8844f0ff41f48b2d03f7212c22b8a9a8387070c42f83e9165a01da0e1c07707d22cb45708077081e0fa41fe8ac1089637a450b418b83f6042c0c541538386054a06ec41706dd02f662280bd0f9901b61fb822680bf091c2ba864d01ba391a02ec05d00da017c61747a38ba23f423d0c54d13911d5e2328f6d07ad1d1e2b98703052e42e23a2c1471fbd0db67fc836c87bb15c41ee47358c46105439a473f8b461cd61b785f28e43168420a862308ca08c4119857f18111bb653e91870e82079c5c246e9a1ae1c92369c5a1004506d630681b48977044c1ff441d8b9212ea175c085083909fe13f82ea878f11541e346c988da33821a9c45906a51b0622486c089a7134c6fd42f789960bda1f7c56d07dd1b162d88cfa8d6b17e46b643538aee0d4a34fc2011afd1a3e014887c8ce319c42cd8a3e8cd317c410e8565004d1366334875309b23a2a011c36f004515162b685448d0b04dc48745ab8ade2ea229fc2fb040a2f5217cc96f0132371417c8dbc896b379c65380991b4d00260eb81eb043e2c6c2fd85570aaa13c4277814702862d8c64b8cfb1636155c0a18d0703ae07ac10f85fb0aaa2d8c79d84e7084213c4277814703ae07ac2fd88ef0baa2c6c8e08f8b020e002404088270a5e0dec25a8c2914a6344c29f4337866e16aa33ccb6b048e4174350464b852a012a318cdeb05f5151e2a38e648c4f08742e981d520061ffc35c461784a2284210cc2192395183e26186828bfb105c10f91868b9f11ac209841714fa34242e180cf22e9124e2a38492885b0e7421645af8b062fbc3ab888487bb05e41ee41e5802607922d5c6ed0b623a145ef4231882608c2172caa305ca3bbc1798cba8b0f06e45c042a787160a9a2b4c151032d14ae23c89f082a734f428381530d691456649819689f3094472e44bb848e07241298e2a890b456c582444f952a100c566434393c2000a192cfd31931066e11a818e832f323c6cc80991bae3f1c049418b81161f9207ecbdd1f062914126847101f901de706819b00ee065c0bc818b03921a3a0c5cfad11ea062c0cdc077233606440cd418b9c1a065c03b81c923360c940c881070bf205e40c586251fee38a44a88514831708740c58ea2849f191447441b791d243cc82d419b820e2f5a0cbcabb089e2c1203bc32500ee34942be919b032e01dc692824f033606dc4ea424f8afa466c117c5fb1be5066e03b8d25033613e40dbc5f90afa37cc8cd419b80ee3494301919b033603b648790db04a21cc4082869101da02cc1178bf88337466c0dc819b0afa065e24285f91be503f609b8f9c80ef349447a83250b2a14542b4919b064a12ec5ee8e0d17ae01dc22781b7153501de2b48e0d23360c9422284bb17ba2f5c12781d1009e2f1421280d10bfe17f43018aaf0b922c1426180770e021a7c2958b3d0a6214dc0828b0317f243fc55985d10cfa3fec8a840779e9e40841a1861f032e01dc1d180fc8ad3466c1928fad0977013c5e285f90ba63f7c0ea821d027e2d9c4fb8339097514ae26e813b21fd145655a844f15fd143687f862717f113e64cb894289d33dbc0df44b1888a) (ReplayFast.packedGroup 6 0x95c19c80a18f92006c01f803d0ece1efc3e382710492114c3338b590ac21f0c8428149014103962098a1e808f2ca467c818717be301200dc7c90036011a05cc253007600fc39e90411b25029e12987788093174c1b04047808e041c02440738ace162c2144049807600f402487950f0628ec2e387b280931efc23b87b2808f02e4023804901ca01cc01c803f15f63f746888d6904ba356c0788385014e3582078c03f00720582072c04701720e0412e80e501e1029e1f080a681e3012468c8039007a2d4402380b901e2096c0908bf90ba6380a078c04900e603c2072c1d900e6012401d80391a4e03946944073817211fa023c049008e11bc03980ee81cb186468f4073808e01cc11a8bf880e7078c05f8049008e42ac28f8073171a37b40da407381ca0d5403940e58a3e00fc01c803d178e351457d818703360dec6ad8d6b06f20392023c047155a097a023c0490172011c1bf85fb05160cf41448381022e441c07480f1046e380c5db85e7038503c601c803d1a9a352c30c8d3e808f012401c80b9007e00f46a28afb046a356c08b80f11a62111402381cb1ad1011e01d803f007200f430c8d6b06f63594244878f0f4e1ed43de82630ade011a0b0cd6b01cb18646b440b98092266c024803b00721e540b0825d1a3e09443c140a78f1609443be4049831e012401d803f0f7e1e543dd82af0e7a11d4373862b0ac21d645c5877b03ba02e411f824d034e13347d980a185ee1f12024c18f009e1efc3d5804900960e3405340498f7e1e5401d803d01ca063c02784630f56012401f87430ac61f1c23883ef0ade44041d887c504c2152c05040a788c60b84024803b007e3894053837f0e850b861ba8bca831f063c0b0c1610f7d0abe01d803f007a1e543c187bb1f4a0b220f7c03b007a40840f7878d05921dfa0f7c6e1007600fc39e418f8f7e013c3d58aad08a21e5401d87bb0ef624ec3d94161807600f4061879501cb1e0c1648251055d029e228803b007e00e401e87950f8e1e0c2b782c906a2181434a40a186fa0dd413e8320803700ec01f803d0c4611a400d80a713a6058435581ab014238740728d9f1c62063c0528ea8831f10641b781ee8143029c4e981ab0c463c4423490fd007600f41be82e106fe44ec1ba833d031e12cc00a80e5011e106470d8e190142372a170c37f0601028601d803d06ea387c1708c650f3602843cf8e208603188c05384690d5601240c780e5166a005c519418f8c460dd425c41618c46029c788846921fa00e401e81611a32439c1be8a87031e10ec6a58b931a1a0f843d9418fa1ce0df45438623007200f41bf913b06ea35046a384b305c210643cf879a82c3063c01f8039014e274c0d48d331aa2058469c8b1b1ff5063e05389d3035200ec01c818f1a3634541808ffb02c2345a180c0a713a606a4234862306fe0dd4259841906de3dfa0c7c0a713a606a43118f1108d2063c061823706fe0dd470184b30bce07ba0c7c1d906760fe40c741d9a01e033a053c039007a17ec5c480a720222d42053cb890e6617ec7fa818f17123f8401f803d16f22f24303837f1799006e311803f007200f400d8b891fca2d445e48ff506ea0dfc25c401b8c46029c00d8ff70f8603cc5568039007a0dbc04981ef0daa2ef40128bba8037274c2b584690c4600e401e801b082a0f941b78bb703de07ac2d885a503b2076c2f88d3709de1b540968ab3095a12744e0837d20da0c0200dc9d30ad607841f2857f03c20d64311849300360df41ba8a528037006c1b3835c8037162401f80390036357c6b38d6b077e140a1b3c4690c4603943f6435988120afa053c4690c46159420c8359014e473c1b383fd0d02039425e43fd807e00e401e8d45185a2e7469c81671aa10d9e20c862306fe0dd425940a78aca0d6439087c508322ab44e98469007200f405380ef003602541b383fd1a923fcc1c0837d1a7635bc2838d6287fb15ac01c83fd0136343a1fec039007a0efc3b687890eee0724129867886cf00fc01c8d6701363442053c419007600f41b380e506ba41c46c08e21014e31921b3c419155a0154006809101b50d7601d803f081d0d6620c89d30c4600ec01f839d07fa399c1ac836701ca0d74207ce2718ce029c6c4436786fe0daa1acc03f00720d641b38d670036029c61644098c4613b4279836f20b217c21f2c039007a1e143b5879d0f36091c0e48fa103190cbe7f58b88855f190c3ad90350f6509b622984510ec507fe00a88d71a1106760ce8aad162906760ff88fb14121a1439d864522b2282412381bf027609b434287310c9a075411c90fb02ee2b6c57b8b55039217fc0ce426d8d0a21940ff8a0904da072447d426d8e7619140ff918b112628220ffc07116162c4c34287310e0604dc0ea81a3a08e34ba02fc1a30aea06442eb805f03fe09b409b86850e621c0c15784d7143204ec271828d0e82173c89842af84da1a143988703026e068c0ff846d00be15d40c884d70bae07545c78a190d6a354a136c1ff034606442eb821f04e9092e2fe823283ff002c34287310e0615d42de813700be06443fa8f51034607fc4f78daf17c107fe00586850e7619143988703026e068c4748be11b5e1ff202fc1a300be064426b85d703fe002c34287310e7619140b88845049609b450a85c3065e214a136c32f1031092e40589f31059)) (q (ReplayFast.packedGroup 6 0x8600f8065043a02a40148125125e0084031869d04fe38bc07d8658804307540548b7b00520a04161846b024a24bc09f857d143a108c09182fa803f00a4032821d03aa032c00f89bd0d71007e0658065005208740168fcb03aa04bc0c8813f016e007c7aa835b04fa3efc041882b067e15f41aa837f0846058452d80210686048c28986308043065403a8185039a3ff41c0806f2086018401041618afa066c0d8412f805208740a6855709a5007e03280cb0052075409f801f1f7e46445b3401f83aa02dc00f8fe7049a087435b84230afa1af40918f851bd614fa00fc21d0d6e108c4ba857d005a075452d801f06861af409784a50a26126c6f58aa902930b9407fc6190fa9032e032802d09d6050c2788d550a4a080c0658381003e2562065c02d09e2019410e8421233219b2032c1d52006032c2ea90d302aa07a4032814901fe0e6411384eb02da38fc705414982aa1754801802d03aa019407f8227115210848d98ede81ff07544ac81fe81970754065821504223f5c82c40cb976e0972039c13713b100b601680cb01fe058413d807302923e7c0ea8827005240320b0c27b00e605247cf828d03aa003425183850706097410d82150a3a34ac188821d1b5645541d082c5115210847328a79026e45ac50791a316662afa0a4cf9f03aa400c1b6825d043503fe016807304f63e7c0ea80ff011e01f41be85b304ba007a07fc5a70b5a00b4065807304f63e7c14682cb03aa128c5c9808f04ba144418884cb0662003410983991f7e20ac10e846b07d2108c6f58cdb0afa05ec09180ff0e4e1cdc2ac8037061103fe10e8c8b0a7e24344c480370bb9032e0168013011e01cc13d8f9f03aa097410d815505b901ce2fd827b1f3e0754039814901fe2b940f28081017e16cc5568a1909d6032a0a4c149070a09ec2c682dc82932ab40044121827e392a039c27b155a17ec7cf81d500e61c4c11f81eb143222b41fc82050056020405f88f3022a3e043184073955a09ec7cf818701fe003413d8a19115a3c340398399058611ac67940ff8bf607545b3900c805b00b400b81d500220a0c07f801f06ee0a1c2e9812105ea42542104121805a075414180ff003e048414340ff805a075407f9003050e0ddc09086b281ff07541038fe7050d00b60a4821d02c2002401680ff0292080c10e8f9f05ba10842118ddf22a1058612e802c81ff05241bb82f5005a0874004825c80bb11a4259402d9f3e07541be82dd003e00b415c85190a224092016c37d003e052410e8f9f0842108c0168ddf159d00b600d8149043a108c240842106fa007c16e838506ee3e7c0ea821b0a320c440aa81931e7634046f5896f005a03fc5dc8025096a017417c834519be0e4c676414986ee0b7435990031f3e0754288851915ba023c86941218ba6145c2aa410da0aa0bf2070c2b701c103c612a81d10b6e17241d18477206a0fac26c8cfc81c3188c20a873f1681031644d811311c102e61a589f4816f1a5c79d40a7814e059c0b98ea0814f35e47644073835240ea01fc2b1078237f48728f8f0df611fc60d81191a4238d201ec59f0b4e060c5cf81b90a4e38e405b403b895e046201cc28d0b09006e01d801b001600e43e3403b8f8e006c005803b0e322e44342403b8036002c01e87c5007600fc3e186850e621a4437180f10bf607745b1807300360ecc1d884e8807b00fc01e9084814308048e040738f7610dc3d940398d0a1c34388401b8f2a01cc00d80c504921f2401d8039021202843b486ef0d42191c38380e10ee6113422b8771163e1db2050c0c5003601cc08482490f9200ec01c821d01421dcc7088a710eda0fa43b78457010a0e8c1e2866501c1028600d8073018a1c1c31d86ff1af61dba039c0c5049200ec01c803d0392028403981a10bfe03842ce86a7209d028608480c480e705fc352904e8037006c039803b007e02843da80a70cc21b8421b87ae814f006c0508073018a1ed4226878f049200ec01c810901c102863e48623018a01cc01d803f007a028438f871d0c8618ac05380b9021a113421b878b04922d643e1410d80e600ec01f803d0f1a1edc12482c916b21dfc222845921021e9205cc0730f7615ec3e4862301421c74315871f0c8600ec01f86f10f5a119460480f0814f00ec01f87b9086e1ec2050c4cd0f8e1f2401f803d210a043200dc073003600ec01f80a70ec21d9439e80b90dd61d7432180a1124a1f22053c073007600fc05382490f1a1cf437385610f261f2401f803d0e2242143c8810d8a8e1f12053c45300e600ec01f8039014e1e3439e86eb0c76042c07040a780e61f2401d803f0e0e0434330859d0dc207bc353873d124a029c13440c580361d9a039c7c700e60314078c03b007a1e0c1648794818b00fc01e86930ac21c4484287c50f92151c3e140a1803600ec01e875f05921d82039c79501421f1c03987ab0f92031400d832f007e00f43b387bf0492116422e8b591d821f0a062c6230f7d01ce00d826d018a1d9c01f803d04921c1c333863b0ac201ca062c56f0f5502863ca87c908c2006c197857d166203141d983b101410316078800d018a0cda078c0f108e21f24230801b065e15f4598812100ee02841528b068243006c01f803d0ece1efc3e3827101420924086863b16b21bfc3e182a7092103c63e4846100360cbc2be8b312182) (ReplayFast.packedGroup 6 0x26744fa908b10a906a63eb863f21d623220d0c56d0e59066e0cd800b0d0a1cc4381813715f21a64697419b95e603640eb80710372243c3978f4f0e621c5c0c9916d10aa2be474f916f199e453c57b4195807606720c9c855049227d20c7c7d1105d05c60b890f4825304a40df417b807e007a0b6c583161905ae1ce825d05a90586120906e8293118c2be804f06720a7c1b8412f8096007c01b892904b632a2092c10917d2304c37741118bf6274c08341038bf62cc207fc2530a0903ae07d806681b3007c005403d807a223a06bc65f0132377425a40cf890a10048d040cb889a0e5205ec28116bd02a6155836a814f200c2b887ca8107109c2808dcc810317a42f58ce4805300a412c407f8c460dbc267407d9e12121c7264073814e0c92037c0c31446118c5d94065975e0504725403d8ae226b201dc03b066a007a01dc03b0996175409b85d7037e007c0ea814319fe1524010841f153a371c60b83230032101427b403b8076093426585d5026e007c2a4802104062db4293403b826e007c2a4818300e206fc032801f0042453c67f814303aa132c2ea803d1b5607542eb84db1b4a00ec3fa4065803e453c8a0403d83aa2d8c00f914f19fe050c26585d508d233a40408f6f1b56312c142803c807747047d34029820600a2016c57906e5006e00d82d08057006c314402980361922010c6bf099615240148fbb00562ef427a860d099e18443048021026e453c0168155007a0df4290803b05b200945ae801900fe26a201ec5491caa2e0a01dcd211d5e3a8c7588eb71a9e0d242af8a8c805b1524265802909ea182435f85d515ba18f416c8f6e805707740f5402985460ad451581ea80431afc010837b0a920b6c2698029064100860108549229e132c2ea8527170616341be802b06260c347bb8bbf1f76384c7f98bed1d4e23fa015c5491dba0b64265852706fa00b4187802a805b152476d914f09963eec27a8ed31fe618341a08ea7099e2a32015c4cb0a92149c5f58327056a0d0c5fb807d1879008601082db037e15242698e550053152465a84f30a92077c2a48beb16c62fdc03e8c348043152416d8b82803f012c004c009005600847e3821d003e00b40ea803d0052129441186ad16c600ec30984af0cde01f4047403b88ca1082014c03d1f8e403410e801f005a01942ab802d003e008401e8fc7043a0024014882306f600ea032c4ef232e208a01ec01f004200247e3821d084211941ea83af075a01cc014900d005a00f41b08f6f049a154c4bb853e807b3f1c10e801f00121084010846507aa0ebc014900d03aa09740478a968053168c014403b8a4a16b4014cd1d084100267e3801f043a0084004802919963c0c45440299f8e087450c801f005a1fec7e3821d0aae3f1c004801f005a1fec529802b00420874277803b093e0bc401480a31b75002600f802d0ff6294c01580211f8e08740048f031432155c277849f11520c1201dc7fb14a6155c59c84ef093e00ec6908411060900ee36f8ca280130b8c00f802d0ff6294c01580211f8e08740ea8a190076119c2ab80090aaa2ce40a5814309de139c64a85d5093e36ac5bf8fdd080a03ac13b403b9f8e007c01687fb14a600ac010821d03aa00ec23485570012155459c814b028613bc27385d516c646b424f8dab1eae033a01dcfc7003e00b43fd8a53005608742ab855509de139c2ea86cb159e2dfa015c01f005a07040de802b05c60892015c60b0b523f1c10e801f07aa1082010cfc7043a108c7e3821d00421c8c11240219f8e0874010802b02321c8c06b80288057008400f802d1f8e4034529821d073e1fec2ab84ef1be500a600f802d05cd00867e3821d0845007e010802b005a175400f8fc70412405c31e4021805600b401080290d7e00ec0104029805200ee10e8556805300a42ea81d520060a0410b81ff1aae0062010c02b005a007c0ea81eb041214a4010837b0cd90086015802d003e0754269803d1bd617544de828103d608246aa84bf0b5a081414683e900ca286409d802916f640dc1618f4100f2143435e857d084600ec24d84a51e5e2aa4172816b00de1c9c398870309be044429582651d8a008465340658b5a0754032403d8baa075410e86271eee400c1e586bb0b6500ae55681d503da0754015855101ce060c00f8fc7041a0a04102802d00522dec161803d027e02dc479406f93da042442b403d8052154407381830d3a40ec7b0827f0e263f74336836301b203ec717402b80de007c7e38209005613ac0b2402b80de3f1c0ea81ed003e2ab4104803d080a08340a1802a80df15542788fde80cb21dc0f64061817a017c42c402185da3b1a00fd00d00ca0874016801f0b46167c2ea892f0042018433680db022e127c81e90ee80c3019410e802d003e175410380210846049449782fb024a24bc80f849d05ca2aa42c480fe8043008400f85d50b1100860a384f300ca087400f85d5125e167c01680610cda00845108df3073d0186032821d003e175449782070b3e00b421083cd08462cec252849b155201cc0a44021805a19b436580da803f019410e81d5003e24bc01084eb0106080c03080210286019400f821d125e01bc279802d0b521e04015842111520204336835f06c603bc3658b7e8107007c0ea8a9680df13ac01481d5152e050c10e81d504063cec030c03d0b65)))) (q (q (q (ReplayFast.packedGroup 6 0x17043e081f1207e1e1c7e789991f2e0714072806b01ea00a2032c04903ba019400f82df00da2abc6628ab909921d1455f81b90d0a16fc39887370e5e140c38b855d1e9e2c848a5916f0a123d9c126856f0e92071c11c406d80ca02bc55f803b00ca2ae40ee8abf03721a14398872f0a061c5c7a78b2122de093486a8239217a05dc194908480cb051c032806d175e056461581dd0bf6174c2d09107009635c432e816509ca17b4073406d8af607740364049961a012455d406d8282061c6c3917a809301b4032857b0bf603c42d08b4316262b7c02582cd03ba17ec2e98d711516172c582839f1b22114423b83f31daa1234126804881e330ac032c1dd0bf601945b140ed827e2172073c1b311c6321c11487f905c6321205cc02d00ed02d66fe80d880db00b400f4051a1e22002016ca9f005a002c87580ed01722c94011802d055611ac430803f0df6039c05a83f7016a01b42b5857d13ca311c028406d874e03c41948369071601b44b140f1843221c408587f281db00b40878dfd08d60aac1ea83af07ae0fa401680b9164a008c899804f0016203c07380ed12922574489887b0b6e090c20540ed901e03b456c899511be16dc121841a81db42644d740e7934225544a28ad2818b0b5c19040b981720314155851f08d642d40278106818b00b408740b9a1d600b400580b90afa15e42b58b2510c21bec58885b7137201441f48c8c80a30e5437b8050817311ac3128c0881531bdc6bd8868805b0e5c016846b2001014671d8b08805b2c9423580a9005a1d340128dfd00a102a654f80c521d60aac23580a906fa0c8418f854f0172175408b8df507d23054073800f004a443c6358dcf1a420d341b286c500be17043fa81a92325039e68480630cfa0c52054c0c5055611ac1b480a90c12183407380ed08d6040c0aa80f0820704b45dc40f18b5a175418a8c8c81db0aac80540e7855611ac54f90eb0a9e39a405c811705f50316155846b018a105c1c083690c1a1e8c2c440c5a1d60aac23583d5070202a450c80251b42045c69a80508173023c1d783d4816f118401140b196aa008a04fc1c911850236887869c810316c405b402393ea02040118af280b317443118668804702c4011807f00b21b4c05c82530b9201dc2a3809f011a238204fc6e5127101fe2b2807e8047027c4a78af702a2008c473841d0b062be2011c0b1018a016404f85150af627243d0810d0bda012c0118037154e101c64c40c581022bca05cc09f129d0206040809f955a02c2040c94f013e020407680b104a607c426b80590afe044412d80b917a6274c47385b7027a1be410789fd02f2039a04fc08111ce16dc058808100b2027c076825312722f0c37c8aa708e21a8403b8e670e061884025409f818a09d2040c0590162094c0f8809f14ee040c57580810a462a9c0898e151591020602c80b103e2094c04f8a7702062bac4ce825b048202040c98077154e03c4564408180b2012c2a18181009602c401b840d010232a20c0c0751e21040e2be846f0c46040c12d80750951027e19f809f08a202c402c853b15d6064c26a409f80b207c4058809f1592064c049804b06de1ac204fc09f154e0a5c57c8c010e1218547408ac8813f016405882530a62150c04f804b0302064e20b86c9075e05d20c0c0b10ba23d4c5758aa7159240d45a28ab0824b14dc2d740c5953e0dba046c48111aa023406283f7058103b62ba88e681cf041c4be40e58c06098c84140b195fa03940388af301ce2be457e800b0d0a1cc438181b9016234ba073cafd0b7a039400586850e621c5c38181b900b2151457c40e5a2da2bf400586850e761914398864d13ea239c12380b916d623a4126899d063606fa070c24101d903766ff80e4816304ec02c8a7703aa007c53e8747154d00260a38ba519de15ec0eb8f7f001233140c0818722f61a7c08640098096002418540af8a9a174c7a940ad852e1f9c1e3409f8a6e2bda02cc0e1013e01642b280af10aa253c4fa8aeb214e2b2202cc9f5015e016457b894f0a6e02b2057caad01c1016602c8af2815b16bc57c409f8336007c04f821f176e04ba04fc09f003e012c02c80ad10a225344f88aa1021200dc20380850162195437740ad813e007c0258037015e20444ef891d052a101c0428f910dae18bc056808b13c502be025809f006e007c05787eb0fd224dc0848295080e3dea057c0af02122152057c2530096027c01b819304d21a8c32880dd1072101c057808b1085037604f804b01ba101c1fd8a9081bb064c12982690d461944025809f006e02c4057808501162a4204fc12500b2027c00f804b01ce17447cc8119004e17d423f80dd0dca32ca04fc125022a007c049809e81bb037404881db03fe2ff204fd0ed01ba027a092c01f00b215441b785d10e6a04644834027803e009a02cc05906660164070874510aa2a9c564894f024a27d2070c19b15f901660cd8afd00b2064c2a685a101c2453c565916d00ee2a9c5648af915ee1b942dc85c715e1038602c85a1032621548b18aa70e562b2202cc0e11066038400f88e714ee21544a789f50696458c02182530df22f445a9805904b503860cd8afd0362217c0708674836327d40cd81b115fa007c473894f154e24e40fc84150dc906c600f81b104a6253a0d8c8e70b7245b437c419b80161a1439d86450336) (ReplayFast.packedGroup 6 0x8c005868503aa2d540078ad6813f0364828800b0d0a2e4400785b501ce29741ab800f011a0904501408d801e2692034cb91001e2d548868a6906562b52023c4010e4e1ce431687310dc61b3c0694039834e07b2015c14b037d003e00581370d0a1cc43818039037e04ec6978b91005601a41d58023075e0eb42d88047001e16d434b80c9215a446201cc0390276023201cc04700161a14015800f0e621c0c09b85730072138a046cbb900d3002c7e3802b008e15cc09b86850e621c0c06c8069037e04ec271828d1782046426e84c5098e12fc5a682df03aa1cbc36c8f4f03e226247c783d322d2182c01183e90b66175410582ff15b62b14716915702a60f8a034c46d131229f2026c7150095011e026814f151500ae005804d026e135c82886850e621c0c046802b008e137409d81be808f027c02684d720a21a14398800f098626044e681dd1e3220c402380fd00462d545354047808e1b32015c08d0d0a2e4402684d70b6a414404f8a8b00560d5c12089ce805704dc34287310e06300414782991a5e16f4397804d0772047c0e989cf0d0a1cec322872f1e9e3cfc59e8b7709f201a407b81bb0f5200aa04fc6850e621c0c09b85d7005e03c2046c04d14c20134342800f011a027c0ee8047004614ec5aa8a9a813f432c0ea808d001e1a5c0268c590d0a1cc438b8703172204dc2da9119072a008c2b18abb180234bc1a3813b0de612540bb8503027237c2046c04d18b21a143988703026e16d40df813b1a5e023452f8394811b2d3c09b804d18b21a143988703037e04ec26e84bf169a34bc5c8800f0b6a051409f819d0baa20ec0118e43107e09244ee404d8016013406c802d0bae003c09b80150d0a1cc438181d5034615f4046839d1632008c05d8866811b003c00581370d0a1cc438181d501b200b402681a30bae00542da80770172027a00ac0150afa11bc0278b97029237cc2fd9132809b002c0ea86850e621c0c09b81a3009901862be8467073a0da46db81ae809b002c06c802d03aa003c342872f1e9e175c03080ed011a02e40268023017620fc2248b55109102ee2de9089157502e606c802d001e175c3128f0f00461bf4582404d88c2013400c8ae90ea24302046c5d7001e002c342873101b20184016873b0c8a16d4856809f0bfe219c696808c813f42b439d86451722135c1ab90c310ce422c4d6408d9316422c4ee406183aa15f4237804f0d2e01840b5806f8d8e10fc00c40618afa08bc286405f84ae008a007c00b0d0a1cc4381800f0a82017c04680bb201226b202fc00f00161a1439887030a824024506400f811a003c26b85b501b20184240800b0d0a1cc439d8c210c8a017c06a802d00ee30541ca405f80c212042a080d9001e135c48f805f0172418a030c8a500c223c4066800f01ea09442a0890f0e76191413380d9005a234c0058b210376436c0348f9d01ee11c439787310e0604142de809f073a12e4831806f0c1a008c4eb8b191362006408d88fd18020ee4147829903a61dd401540f5811a223a075c46d0d6a354c0f6405f801e002c02f889d0d0a22546108730819b018400580cd0d0a1cec32287310a82075407589df0e8e273a075c541011a03ac3a3898c81d736144c140d590fe094407a40cd811a135c07380d8813f135c60a406180c2002c00780d9019a00b420981bf0276027c87186850e621c0c09b85b509c60a3459b80cb8196008a04fc0d9019a00b426b809f0ae6063a04fc5b5001e002c09b868517221cc438180cd01b200b407581bf0276023427180d5013e09443fb40eb8f9a309440580d517c102ee342824f0e7501860058137011a003c26b805f113a268403090da811b002c09b84d7001e023460a9062811b02340838077021e002c34287310e0604dc0df80bb0a59023607580cd011a040a087c02d01b102361d58465001617ec26b81bf027602342ea86850e621c0c09b80d9033a2af45e04103819a135c087812919e9035614682931c86012c82f8022819b033400586850e76191408180d508ae1f7a06ac9df01aa1f4a081c00b0d0a1cec322800f0222040c4ef80d581aa2e82088c00b026e2d2483141038d0a1cc43678b86819b002c3428731001e2d1c00586850e621b3c381813703f640244338be9157501be2248da4801f468c0078cd9026e1a1439881d50e0607b409d8d2f1839003e2fd8cd90d0a1cc438181d5026e003c30084d70bae286409d8d09230240cc26e819d097e17542d983b5119a01ba007c60109ae03640168103001604dc34287310e0605c453e8b8f08da3d84007814d022e2aca007c00f002646b408380cc820716f406c8413021e15045968102821f0364085c4130ead040e06c860109ae003c2ed87310e061bb40df903b19ea1fd204fc28d0a82135c0be809f1182040c085904901e9042e06c89df1782418c07383ab0a35040e0be805f117a225443f848321a2121c7ce409f82fa150426b88c1139e027c07a8633077a36c207ac09f04cd03c62b98d9a81cf104c03240e5805a02aa057c247101e0aea055c01f11a101b60428be907e202aa035c013227901963a08c0b02ea08cc3548931180501260dc894a805301240328ab5003e2b5c110802d20a22a145568b1103721a1407d87310dc600a4232841316562bd4011402995ae2bfc22883f515fe1a1439c862d15ae)) (q (ReplayFast.packedGroup 6 0xddc76b404d809606740d783771959012e0258cb5009a3b7c0d983771db1013665a80a31b1d012e76e8cb50346012c76f8ed9094606ec24c8383009906ee65a81bb01460df47228ed9095a012c76e41bb83763914051c0a31b5906ee7708edb094e12bc0dd83cb00be36b421580991c462e4c6f741bb884212ac2f84071888e112c03841b985be0a6a0dac2df059d012e176804a83670bc402541b185e6012a0d7c2ef009500de01b804a835b14f402541a98a86012a0d1c30300950676183804a83370fec0254195859a012a0c7c4250769008e1698022830f09bc011418584c2008a0c1c33b0045060623e80228187030c011417d8762008a0bdc3b3004505e6231802282e3117c011416b88ba008a0acc5f9004505562e384d080cb1e6403240e7807e039a056c573015900fe2d0803e82a7007c069414f9e321a845d0412f82a605540a7802d003e04ba0aac0e5029d054e046845900d1053e019845700d105366ed83e107b237620a5c537071d05261f48aa48183030401141418462007c055812f843e04ba06ac0d5234d02be084867a80030004057413980022c4209bc00102f504be000812e81530004054403f800200fa096c001134504ae000812a8253000430b411f80022c8a08dc0011629044600090e8821f00041224103800226e2080c001144d03f6000891881f7000437a40f58002229a078c00115dd03860008d2081b3000446240d5800238e2069c0011251033e000855a819b000489340cb8002322a064c00115c5031e00089948177000456940b9800225e205ac001142102c60008a62814f0004537409f80022742046c001151d01c60008a8080d30004434405580021f82028c001162d01260008b08808f00044c2403d8002224201dc001135d00ce0008abe80570004221914d162100a60008962804b0004480401d8756008a00ac5fb03ba16ca007c8fb03922822005c1c9124d000600a800f000215ac2bc80250372418c03b80b514fd0006000800f002a00742228071001645046d28025801e00540388c0f001e01c4335401d888a01c406c800b0d0a1cc42da802d08de118401191b1019e121451691a12122011c14880a68003003c03880d900161a1439d86450e62175c00a85b50002007401680770c4a30243fa8395090a28b401e8f2311d21f7a00ec001001e01c400a85d7001618948a08613181217e43fa85df1b49000600a8025001e02d403881bf035a00ac02a801500ee041c068800b0d0a1cc437185d70b6a18948a086730c260e540118101003a3f9c0c2822b17ca28e40008074804b003c05a80d9002a06e42eb80251be6060c7a3831d0449009600586850e6201c408385b5016a01dc38b80d9229e0ab46148329004a0e5439d8645005228b401989a113e62232019c1b911d2094436e402981b2453c03881070bae15c401488ed11423ee44454029a29e160c7208df2804b18044518a8312e500560dc85bd004a00a400a803b228220cc019403b8052003c0128579037e0364156868d15cd00560df8029004a003c01d80d90a92293c3358049002a14e433581b9121e1cec322872f1e9e1cc438b806920c634b402884b1157101a651691a10c6a0a745d04051957618d456f4049837235f201dc029004a003c06c8e870b7a06e456590f9228200ce3358f50805301c40074025801e01c4068800f0372243c0df8143016a009447e8abb00524504545845520c6090c4d681d715be41a40584029801e009405a80d9002a42f48a78023065210c40194025801e02d406c81b9121e1cc438b8025004600a485e914f065200cc23c8adb16b62372019c1b9121e1cc437180490d82140a014c00f016a06e48a0853b20c6003c0dc890f0e5e3d3c39887170016468c0ea916f0329009600780b5037e050c01581b9121e1cbc7a787310e2e1a442de80152282002c0ea803b20d2468c7a88c53004a11c459a8539016617645048c0711f500968788f3f1411005600580d9073a003c15690bd06fa0c8400780d9217a0ce42bc82ad15ce06fc0128a2b229e06e4487873b0c8a139c7b78015129611c454c89b10fbe206c4748804802b003c7b785f90372243c39d86450e5e3d3c014840503ca3ccc00a40298a6a003a00ac7df10ce005440d88e90c32014200ac81b0372243c39d864516d61f7a007c00f002a218c06c808d00d200a400a80b9013e00ca05cc00f037200b44608a7320c5027e014801500d200b40df8d09118203ec046800f0b6a002c34287311722027c7b091112076018c0638713040e0d5c74484132225027e2da80ca811b00a400a800f1f8101a60148015001e3f0460a80fb03722cfc007806908ae2ad2034c00f10c500a600a8069001e218c00580290c6a2b5a034c0150372003c04680fb00d2094444c886280d3003c5014015801e00541a6800b03aa3054342873b0c8a1cbc7a787310e2e19340078a03161a23dc5bb824716d60234126916f076e43ec11d8b0b2382175457640158016003c0dc85d700d215f4027846f01b2075434b8a0301c2023400a806e80d3414400781b901b201a42b186c901fa0234501800f0482418c60c8ab480d3002c0ea90510d0a2e4400785b50046027c53d835700161a143978f4f037202e40348475211a023479f82230e0a27aa05cc00f15fd027e06c8469013e10fc364800f14ba) (ReplayFast.packedGroup 6 0x4142e48ba71ba5008e110825b01a604ac011802b01c210e2015c2210031008e110825b01a601dc0118595043e27dc5cb85571bd63b3a011c0e1004a44ac028401782120582006c4290c820e54350813d11d22fcc15d800c8013008c0658051027216dc004812f00d202d4124838907220e541ab84290ac23d3c368863b0056068408d81dd00a2002400f8121002e1a5c7a680c90152012200bc01f03ba002403482490b6e04bc0198085002e012401c828d020220d40308041034e447407140398066236c1e4402b8046032c004812f027216dc05a8069049200a412980ae8047075c58e4021802202aa00bc1d71a461d2c06f401599921732009c11304a221ca008c009002200ac000810700a218442b581d721ae008c07080210142005406190451352093410387250302012c194837d070214bc009401580020044004802301c2008401f81d721ae00ac3088039208a26a457282070e4a005c0c78014807302fc00080110046002407080210142041c1cd803909de2c6a01cc16509e603147b7402383ae0004008830b205213bc10f88368043008406a401191a20774021823f02ee08ec126802300660024008800100720344110804f0c02091c00f80e1074a112426b89eb11b211e42e386db144a187c5b787530cb6193436786e30d5e2eb47408593085e021c13981b902760d240cf404f8256008c01985b9002211240ee80430476093400480b501c23dc2021c011004600cc22485b9000200e40278043003e0a8c27d813b016a091c09582ba809f02fc0ee86e90001010e05f81dd00023dbc0f640238002075c86b8dc314ea04dc154814308f5000600481070002039405a8009002200e401984490045000600881390012019c1f48051007215d42db8001013e091c0eb813d0576112405881e104ea042c3a081ed014e05d410f8127051a171c23c85a31f4e2df412686388003010c22581390b6e00e4004800113d5010e028832b089604e426185b702aa10bc0e786e70ac216ac0bb843c80571834004802a80730024012402382722adc000c13d0001004606180110bf605e400481810046012c2d8832906fa0e0411d91c300a204ac572824d1aae004e7f1811a8023041c004c009049a004c06180b30086004406481fd0119002600980bf001201bc46840098026030c0598043001204e40eb823900a205dc26180cf0022017c38e862b1eb60232009d0450086002401c804f1c0201d400983ef002e0374055401388d2004c06e806a80eb11a4833404f80860044004813902020024027813904be077411f817700a2130c02f87190c9e1a645be405f8b56023201cc5b1008608fc01c867e809f010c2348cf9087e0fbc0be81830309010e02181790c4a302402181790186013c0d59176809f030c34d4043801204e4028804300e2013c024808d065601d401481dd047e05dc379871d0c56017a03ac08d0656002409c84c30b6e01d42cd81cf17f608ec315824d0eb2364a027c04f009101d6046832b02aa0322027c0750166010c2238051005201e43a986e316c2013c053407988ea2e2c05a407588ea02fc03a86e30dee01bc05a8c43006501d603a84470166013c0284075845a0232037c6c9003d013e195873d085e02ea025c0c302f2061a021c1d70bf615f4237804f214a33e40cc86c700de2e3405e8397003e18942f085e30122045c63440198b2a04e42db857d016a00ec07e8019009237cc0898159167a032c2238688803300ec094804f08de15f487f8145027e2d5c12e8075093e048c5c680ef00f204c2008c04f08de15f421f8cf90d8e006484b80aa801b00f4021804680070034556800d009614c400885d106ee0dec85185290b4e000a025c011001a174429885ad06ee0dec292400d801a0acc074400d80960ac400f80830a62087c006406380261b22025cdeb010608c4016808d061a0c5c09c801107160a343408025027a018c025806880c714c41a980430d8619044e381731212018c611408381fe37ac1c5828d005a012404680c9010611cc11e80508107007418b808e80bf012479c80c8809b05c402f404b8a62287c53e8b4b09a61f8a006c00d009500460268011056239a2039c3f708ee094c338404d809a03fc03981f106ee14c41bd825f02662c2c501825302ba020a099c1f104be07c40ae85370266094c50440ff85621c6a039c073009a06b418b82b10a6e045c56b8aff14060fdc0898379207e3962039c95f009a14c456d8073082e007a039c5d30bea2c0c504811307ee0ffc4d5869f00e5028e00e808f82e20f42026c04d062e0ac40478e690a623d4c2cf80a301fe14dc50440ff8a623d4c2cf80a301fe092401687210a6e219207fc5311ea6167c05182530b6e14c47a985bb0c4600b42328537198e2a243908a2f08b22192051c623005a11945428ad714061c841298b3110c615ac12488090b1e03fa047c04d056214c47348f530ba6257c03dc53712b50136298801106de17da008c1ad0235003629885f7095a2f640d6811b009a003400880910baa01ea026c5310bee12b45ec9003035a046c1bb804d033a11945ec8b93014601ac047419d92b2024a03dc4ad0a6217dc5ec8b9320060ddc1e5804d00f603a615e8dea80f712b400c807b0b66132c7f880a386c624840748068809b004c26980908097012c0268cb10362))) (q (q (ReplayFast.packedGroup 6 0xf5a02fc041001200dc02585a322fd008601b8021004e010400483d707a20c6402f402180420116034802680430164014802100470ba40514021806e009c0278029002e008c4d0825b008a00840ae806508f206247d88e8e80b300dc23280330979011e1fb8058806f011c08b800d006e005c06d40778062160403b8019005e257c01e82db0a5101de018895f124e2444013806112a612ec4a3406f801a256a018c01b0b0600344b0401ba062006c12382530b06072413381510d46195c018401b8b0623f42c1801b02a2009c120824909fe219c4d68adf011601bc017800b00e62aec81583f1009a376200dc58311fa01dc29b85b70036094c2c184ff00f215ac2be8a8b1012291c433850300de009a03cc15103e213fc086809301ae326a03bc01b02da160c4e488fc8037006c01d8026803705b40a882530b06006c018c1f501162b7a00dc5b70982006c01881d102a2094c2e2868b0c6e195c2ae875b0d4604d413481050b0613fc03b8adf171600e4896847900e205f40bd89a111e244d458d4077820a2e2c2388043007207c456f912d08f201c40ac89a11e6e002c0a640318b8a1ca434389b68037094c2e2859b02a226dc0fb8f590d16195c07b855d0d4604d4133803104f20f7c00d9013036a009a02ec117070e0dec08a804700b901d64828403104101a608b802d00d20452005c8ef0015010e021800a807300e40054037806e002a000c001007a009a000c001022d007e4ef801f153500ae023847108f200aa038c47108f205ac02384b6809301240054059822627aa000c059000101be0c9800080d71e8c00040698e420002033c3ed0001018e881800080c31594000405fa2ba000202acb31000101467338000809f0cb4000404d88320002025c5ef000101262f48000808f188c00040438bca0002020c417000100f62a580008077153400040398bda000201bc5eb000100ce20a8000805f0034814402b82d612ca010c38306fa0082014c001082e009e013800a804b36cc0b98c3e803f01cc49e400b80022ab40178029001a2edc21a800b04a63822005cbb70016208449384bb1221002e5db80010016007c012856520aa00ac436819702a20474493400b800200ac00f80250c46006421a9003033600dc6588415120a002c48581a90c9632d4655868f1ebe0d3a005c0010056007c00c8037004a051c03f886b20aa21b464e8569001500ae00f802b005f2edc12d402b8052007e00086231f8a106400f402983d635d44f440258002188c01284191f9100960008f7f0c46007c80180290ba2133c2f98415004a241448580370c963204655813d057e3d7c4354029803e3dfc0128d8b006e32b40af865c804b007c7bf825b216d00660b78000802f0024847401387ee11cc72c400988da0024008c093001b2ab4000400988ca046406d4001802e00041998017000200fc09b80e10156087c0a9901480030024006800101ea032c00980b5007a00a400881390b6e005c0738071019a08cc1c883e902921b641f180ba801300a40198009007a00a400b80e7002e004c06682e908da002401e802900221614032830f1b8244a466980991c0d004e01480fb0032004c08181390b6e04bc21486450056015401780b48027006401c803b016a00a409c85b7023e012400980248077005c01e80010052039a01cc0010075006600480fd003204bc00b801d007a010401c80dc808300a408f4039803204bc00b80630079006601c8049002e006401e4039801200ec05a8251016a04e42db8d588057040c01480fb005604e2014c017004700b444b802703d50046014800d002e008c0088039002e0034000846d02721614146803d005a29f407380b50d9204ec12091750182014407d80710c1d00f6006800102a60034000801f122900e6014800d002e000409c803d0072050400b80ed01022dca01cc0170b0a0a34236802d14fa039c3648047027604b48ba80b3018210cc0284023802e00340008139023600e406380b9007a06542c28231005a0a344d0812d07ee008c02381130ae603e424740398236005c00681390192065453e80b5027609440a580508053003400081390072046c01489eb036e031a01cc017001a0644008c275004e000400b802d14fa092c68485d5002100a600b800d027215d400080f1032213040ca802d14fa039c09d8d090022168c631828d09c21a0c38580230c8a23a405a400d801a00a4019c0b5001201a401d810f01f604e42db812f08521914845400d8052009405a80d9020604bc09c80690b6e0032017c0e1174100ae2db812f071205fc04680b51b5201a2014c12f0272005c01680290206009402884c303522902014c029002e00b46f540298052005c01685568053002400b802d003e034c12d80271d9d008e4d08451008d008600e804c8023005c01f802d002229f4364918703ce03aa00cc4130145005e0958019025e00cc05a80690b7200840048017007500860958019006601a405a8111029d006601980b5004204ac00f80110076008c0468019004a00a409d813d02b604e2014c3dd00a1008e008803b025203f405a85b908aa06341d4902302c2116c30a8111005e28640a38139052e02b41dd80a50785008601180210075008e05a8029004600ac0468455006500ae0e882410442096c069812b043e2f8c1ca867b0d0e) (ReplayFast.packedGroup 5 0x160018005003200342e2803100f6002c26090c50022002426e81670881004600c800d003e249c03d8007027a058c43c850b0e1e1c0c78c8d030fe200a449a400980320034493800b098201ec2e2803112d2137412680090e021c2c8228f4f0c8a186c5d087f1018611e44a3400b803201ba002c019000600145018005004a00042988031000e173400a870f0e06340c45289cf00ce00a401b80b713fe0bac40d400582a200c4442825300261d543ad81730cae19140fa809d04d5000e001800b090200141f4811701b5000e525800b090200340028095208a000c023811718dd002e0028017001a002c12d800507d20044044813100a600b2008c00d0016096c002801107e210d40498c5480230034005825b002200b462a400b804e006400080430bf6075c01a805100760064002800b005e003401f801d1866315c1df801b00450076013800507d2007404d83db19aa30e201fc00518be026c6244035800a0fa400580350942036a01ac027003200141f485fb00022c6c0eb800b0086003406d849700aa00d401d857d0f2d005e01f83f1004e006400b800d07d200740208adb00922502002c0450009012629b8012808b00e40004005800a32f4006825e800b001400681d7005e304464c8c5d03e6003403b8ce700ba2dfa00cc019004d000e0018074803b007403540418006113a01fc003155d00d600e80348077000c1634037803a12a2019c01d01e500b600189048053007478840258006277a011c003156900860018ab8803f000c49e401d8092000200cc03b0001004e018815104a6221430e87550b32198a002c00d00110006002800d0012096c000800d0026024c5f38c410a1e05cc04b8c5480030034004825b0002055c82a8168800b003400c81d7005e304400e8117005e00340eb8c110009007602684fc8037000c006893d13be006455d81251572018400f8aae802f000c4ef83f113d5004e009802f0cbd004e006825b001200946d14009983e016a001c0270006010400483d0800700dc00185a30052012a001c0390012009c1e883af006e0f5c15082b3005a00fc0018c0919ba15fa001c00d008a009c020801b0902008c01380410012006c12d8013002e122c0018dd108ea007200bc013003611dc21a4013804e010405180270082096c00b8057004e010400b801b005a10d41fb80131c1e044c032818a8007122c0048037009600842d18003079d008603e8f048037009c00d882100c6006c4108465008a016401980688037009c01089eb006e00fc027802d15b6017c022805913422b344a08a67048216dc2b985c900360f9c3a7405f8082002402f80698632)) (q (ReplayFast.packedGroup 2 0x240268005001a003c4918003102e01b45d5810500e1000e00c8005001e28040018007000200341d183f10a62002c4e588cf140d003e1d183f1004e0024006804d000a257c51f839b005500260028021000a2c0c00280091411002e0008039005200cc007825b10da3ae2004c005001a2b6c03980770349) (ReplayFast.packedGroup 0 0x27000600f40004003800a00840028adb004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27654 : (runProg 6 (evenMask 217) (s27654,get4 s27654 0) p27654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h103 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u88 := (R (R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96) u120 120)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27654 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4974,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1369,(R Z5638 u96 96),Z1369,Z1369⟩,⟨Z2254,Z6644,Z2254,Z2254⟩,⟨(R u62 Z3192 62),Z7270,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z431 65),Z5225,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),Z5736,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R (R Z6796 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3534,(R Z7581 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5310 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,Z5841,Z1835,Z1835⟩,⟨Z2619,(R Z6895 u74 74),Z2619,Z2619⟩,⟨Z3775,Z7790,Z3775,Z3775⟩⟩,⟨⟨Z1046,(R Z5538 u117 117),Z1046,Z1046⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6212,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z2825,(R Z7056 u74 74),Z2825,Z2825⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4993 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,Z5664,Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6716 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7339,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5242 u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1740,Z5762,Z1740,Z1740⟩,⟨Z2489,(R (R Z6831 u68 68) u88 88),Z2489,Z2489⟩,⟨Z3615,Z7628,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R Z5437 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u68 68),Z5930,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2658,Z6924,Z2658,Z2658⟩,⟨Z3823,Z7828,Z3823,Z3823⟩⟩,⟨⟨Z1100,(R (R Z5569 u56 56) u120 120),Z1100,Z1100⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R (R (R Z7118 u28 28) u74 74) u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4501 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5018 u56 56) u120 120),Z247,Z247⟩,⟨(R u62 Z1504 62),(R Z5689 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2345,(R (R Z6740 u68 68) u74 74),Z2345,Z2345⟩,⟨Z3382,(R Z7449 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z632,(R Z5264 u117 117),Z632,Z632⟩,⟨Z1760,(R Z5789 u107 107),Z1760,Z1760⟩,⟨(R u57 Z2509 57),(R Z6854 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R Z7708 u88 88),Z3677,Z3677⟩⟩,⟨⟨Z897,(R Z5474 u107 107),Z897,Z897⟩,⟨Z1925,(R Z6012 u68 68),Z1925,Z1925⟩,⟨(R u20 Z2681 20),Z6974,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3873⟩,⟨⟨(R u7 Z1146 7),(R Z5596 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2154,(R Z6452 u88 88),Z2154,Z2154⟩,⟨(R u57 Z3021 57),(R Z7155 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4681 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5040,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5714 u56 56) u120 120),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u126 Z2382 126),(R Z6762 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩,⟨⟨Z676,Z5285,Z676,Z676⟩,⟨Z1819,(R (R Z5812 u107 107) u117 117),Z1819,Z1819⟩,⟨Z2585,(R Z6877 u68 68),Z2585,Z2585⟩,⟨Z3733,(R Z7766 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1962,(R Z6108 u74 74),Z1962,Z1962⟩,⟨Z2738,Z7016,Z2738,Z2738⟩,(R Z4071 u96 96)⟩,⟨⟨(R u121 Z1277 121),(R Z5615 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z6532 u88 88),Z2207,Z2207⟩,⟨Z3103,(R Z7239 u88 88),Z3103,Z3103⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4979 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1375,(R (R (R Z5644 u56 56) u96 96) u120 120),Z1375,Z1375⟩,⟨(R u12 Z2258 12),Z6664,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3197 126),Z7278,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,Z5229,Z493,Z493⟩,⟨(R u65 Z1703 65),(R (R Z5744 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z6802 u68 68),Z2463,Z2463⟩,⟨Z3575,(R Z7593 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z770 12),Z5424,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1842,(R (R Z5850 u56 56) u120 120),Z1842,Z1842⟩,⟨Z2634,(R Z6899 u74 74),Z2634,Z2634⟩,⟨Z3782,Z7794,Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5544,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u103 Z2024 103),Z6244,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7062 u74 74),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5003 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1464,(R (R Z5669 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2304,(R (R Z6720 u68 68) u88 88),Z2304,Z2304⟩,⟨Z3319,Z7393,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z564 12),Z5247,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨Z2495,(R (R Z6839 u28 28) u68 68),Z2495,Z2495⟩,⟨Z3619,Z7674,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R Z5441 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5964 u68 68),Z1871,Z1871⟩,⟨Z2662,Z6931,Z2662,Z2662⟩,⟨Z3835,Z7839,Z3835,Z3835⟩⟩,⟨⟨Z1109,(R Z5577 u117 117),Z1109,Z1109⟩,⟨Z2105,Z6380,Z2105,Z2105⟩,⟨(R u121 Z2959 121),(R (R Z7128 u28 28) u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R Z5025 u107 107) u117 117),Z290,Z290⟩,⟨(R u62 Z1516 62),(R (R Z5695 u56 56) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2354 62),(R (R Z6745 u68 68) u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z7457,Z3388,Z3388⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5269,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1764,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1764,Z1764⟩,⟨(R u57 Z2518 57),(R Z6858 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R Z7728 u88 88),Z3696,Z3696⟩⟩,⟨⟨Z909,(R Z5479 u107 107),Z909,Z909⟩,⟨Z1931,(R Z6028 u68 68),Z1931,Z1931⟩,⟨Z2695,Z6978,Z2695,Z2695⟩,Z3877⟩,⟨⟨(R u20 Z1193 20),(R Z5601 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2162,Z6472,Z2162,Z2162⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7171 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5054 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5719 u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),(R Z6780 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R (R Z7512 u28 28) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5290,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1823,(R Z5819 u117 117),Z1823,Z1823⟩,⟨Z2593,(R Z6881 u68 68),Z2593,Z2593⟩,⟨Z3739,Z7772,Z3739,Z3739⟩⟩,⟨⟨(R u20 Z977 20),(R Z5511 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1971,(R (R Z6128 u74 74) u88 88),Z1971,Z1971⟩,⟨(R Z2745 u61 61),Z7024,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4195⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5621 u96 96) u107 107) u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2242,(R Z6560 u28 28),Z2242,Z2242⟩,⟨Z3115,(R Z7248 u28 28),Z3115,Z3115⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4983 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1388,(R (R (R Z5650 u56 56) u96 96) u120 120),Z1388,Z1388⟩,⟨(R u12 Z2262 12),Z6685,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3207 126),Z7288,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5233,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1723,(R Z5753 u107 107),Z1723,Z1723⟩,⟨(R Z2478 u64 64),(R Z6809 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3591,Z7603,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5428 u56 56) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1847,(R (R Z5860 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2642,Z6911,Z2642,Z2642⟩,⟨Z3787,Z7801,Z3787,Z3787⟩⟩,⟨⟨Z1076,(R Z5552 u107 107),Z1076,Z1076⟩,⟨(R (R Z2053 u39 39) u56 56),Z6260,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2939 57),(R Z7075 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1472 u61 61),(R Z5674 u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2318 u61 61),(R Z6729 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3328,Z7428,Z3328,Z3328⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5254 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1752,Z5772,Z1752,Z1752⟩,⟨Z2500,(R (R Z6844 u28 28) u68 68),Z2500,Z2500⟩,⟨Z3644,(R (R Z7691 u28 28) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),Z5457,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u39 39),(R Z5980 u68 68),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2666,Z6940,Z2666,Z2666⟩,⟨Z3859,Z7848,Z3859,Z3859⟩⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z5587 u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2126 121),Z6404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R Z7142 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5030,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u63 Z1557 63),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2362 62),(R (R Z6753 u68 68) u88 88),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3434,Z7469,Z3434,Z3434⟩⟩,⟨⟨Z652,(R Z5273 u117 117),Z652,Z652⟩,⟨(R Z1788 u39 39),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2547 121),(R Z6865 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,(R Z7743 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z926 20),Z5488,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1948,Z6056,Z1948,Z1948⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6986 u88 88),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩,⟨⟨(R u57 Z1248 57),(R Z5606 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6497 u88 88),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z3046 121),Z7193,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4926⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5214,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),Z5725,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z6785 u68 68),Z2401,Z2401⟩,⟨Z3505,(R Z7520 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5295 u56 56) u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1827,(R Z5824 u117 117),Z1827,Z1827⟩,⟨Z2602,(R Z6887 u74 74),Z2602,Z2602⟩,⟨Z3754,Z7778,Z3754,Z3754⟩⟩,⟨⟨(R u20 Z986 20),(R Z5515 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1975,(R Z6152 u74 74),Z1975,Z1975⟩,⟨(R u62 Z2781 62),(R Z7038 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4223⟩,⟨⟨Z1341,(R Z5626 u96 96),Z1341,Z1341⟩,⟨(R u12 Z2246 12),Z6584,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3119 u122 122),Z7258,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4963 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4987 u96 96) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1392,(R Z5659 u117 117),Z1392,Z1392⟩,⟨Z2285,Z6704,Z2285,Z2285⟩,⟨(R u63 Z3231 63),Z7335,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5238 u96 96) u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1732,(R (R Z5757 u107 107) u117 117),Z1732,Z1732⟩,⟨Z2485,(R Z6814 u68 68),Z2485,Z2485⟩,⟨Z3610,Z7608,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5433 u96 96),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1856,Z5878,Z1856,Z1856⟩,⟨Z2649,Z6920,Z2649,Z2649⟩,⟨Z3805,Z7823,Z3805,Z3805⟩⟩,⟨⟨Z1082,Z5561,Z1082,Z1082⟩,⟨(R u103 Z2058 103),Z6284,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2946 57),(R (R Z7097 u28 28) u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5013,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1495 u94 94),Z5680,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2325,(R (R Z6735 u68 68) u74 74),Z2325,Z2325⟩,⟨Z3341,(R Z7444 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z620,(R Z5259 u107 107),Z620,Z620⟩,⟨Z1756,(R (R Z5780 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2504,(R Z6849 u68 68),Z2504,Z2504⟩,⟨Z3656,(R Z7701 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z859,Z5466,Z859,Z859⟩,⟨Z1902,(R Z5996 u68 68),Z1902,Z1902⟩,⟨Z2674,Z6965,Z2674,Z2674⟩,Z3863⟩,⟨⟨(R u7 Z1137 7),(R Z5591 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2141,Z6428,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7147 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5036,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1574,Z5709,Z1574,Z1574⟩,⟨(R u62 Z2368 62),(R Z6757 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,Z7483,Z3443,Z3443⟩⟩,⟨⟨Z657,(R Z5279 u107 107),Z657,Z657⟩,⟨Z1794,(R Z5805 u107 107),Z1794,Z1794⟩,⟨Z2566,(R Z6869 u68 68),Z2566,Z2566⟩,⟨Z3716,(R Z7752 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5495 u117 117),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨Z2723,(R Z6999 u28 28),Z2723,Z2723⟩,Z3885⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z5611 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2194,(R Z6512 u88 88),Z2194,Z2194⟩,⟨(R Z3092 u64 64),Z7223,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4930⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5219 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1674 1),Z5730,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2413 63),(R Z6790 u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3525,Z7538,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1831,Z1831⟩,⟨(R Z2610 u122 122),(R (R Z6891 u28 28) u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3760,Z7786,Z3760,Z3760⟩⟩,⟨⟨Z1032,(R Z5519 u96 96),Z1032,Z1032⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6188,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 Z2815 126),(R Z7045 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4339⟩,⟨⟨(R Z1364 u28 28),(R Z5632 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z6620,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7265,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4975 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1372,(R (R (R Z5640 u56 56) u96 96) u120 120),Z1372,Z1372⟩,⟨(R u12 Z2255 12),Z6652,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u62 Z3193 62),Z7273,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z436 u74 74),(R Z5226 u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u65 Z1698 65),(R Z5739 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2458,(R Z6797 u68 68),Z2458,Z2458⟩,⟨Z3550,(R Z7584 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),Z5419,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,(R (R Z5844 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2620,(R Z6896 u74 74),Z2620,Z2620⟩,⟨Z3776,Z7791,Z3776,Z3776⟩⟩,⟨⟨Z1047,(R (R Z5539 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6216,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u63 Z2836 63),(R (R Z7058 u28 28) u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4995,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1450,Z5665,Z1450,Z1450⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6717 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3302 126),(R Z7360 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5243 u96 96) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1741,Z5763,Z1741,Z1741⟩,⟨Z2490,(R (R Z6832 u68 68) u88 88),Z2490,Z2490⟩,⟨Z3616,(R (R Z7633 u28 28) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R Z5438 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1868 u68 68),Z5942,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2659,Z6925,Z2659,Z2659⟩,⟨Z3825,Z7829,Z3825,Z3825⟩⟩,⟨⟨Z1101,Z5570,Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z6332,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R (R Z7119 u74 74) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4503 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5021 u107 107),Z267,Z267⟩,⟨(R u62 Z1509 62),(R (R Z5690 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,(R (R Z6741 u68 68) u74 74),Z2346,Z2346⟩,⟨Z3384,(R Z7450 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z635,(R (R Z5265 u56 56) u120 120),Z635,Z635⟩,⟨Z1761,(R Z5790 u107 107),Z1761,Z1761⟩,⟨(R u57 Z2512 57),(R Z6855 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3679,(R Z7714 u88 88),Z3679,Z3679⟩⟩,⟨⟨(R u90 Z899 90),(R Z5475 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1926,(R Z6016 u68 68),Z1926,Z1926⟩,⟨(R u20 Z2682 20),Z6975,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3874⟩,⟨⟨(R u7 Z1148 7),(R Z5598 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,(R Z6456 u28 28),Z2157,Z2157⟩,⟨(R u57 Z3022 57),(R Z7158 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5044 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1609,Z5715,Z1609,Z1609⟩,⟨(R u126 Z2384 126),(R Z6764 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,Z7497,Z3452,Z3452⟩⟩,⟨⟨Z677,Z5286,Z677,Z677⟩,⟨Z1820,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1820,Z1820⟩,⟨Z2586,(R Z6878 u68 68),Z2586,Z2586⟩,⟨Z3735,(R Z7768 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5506 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1963,(R Z6112 u74 74),Z1963,Z1963⟩,⟨(R Z2740 u61 61),Z7018,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4079⟩,⟨⟨(R u121 Z1279 121),(R (R Z5617 u96 96) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z6533 u28 28),Z2210,Z2210⟩,⟨Z3104,(R Z7241 u88 88),Z3104,Z3104⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4980 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1376,(R Z5645 u96 96),Z1376,Z1376⟩,⟨Z2259,Z6672,Z2259,Z2259⟩,⟨(R u126 Z3198 126),Z7283,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z503 12),Z5230,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z6804 u68 68),Z2472,Z2472⟩,⟨Z3577,(R Z7595 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u12 Z771 12),Z5425,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1844,(R (R Z5854 u56 56) u120 120),Z1844,Z1844⟩,⟨Z2635,(R Z6900 u74 74),Z2635,Z2635⟩,⟨Z3783,Z7796,Z3783,Z3783⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5547 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2030,Z6248,Z2030,Z2030⟩,⟨(R u57 Z2935 57),(R (R Z7071 u74 74) u88 88),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4435 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1469 u61 61),Z5670,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2310,(R Z6723 u68 68),Z2310,Z2310⟩,⟨Z3322,(R Z7412 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5248,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1749,Z5769,Z1749,Z1749⟩,⟨Z2497,(R (R Z6840 u28 28) u68 68),Z2497,Z2497⟩,⟨Z3620,Z7683,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),Z5448,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5968 u68 68),Z1879,Z1879⟩,⟨Z2663,(R Z6936 u28 28),Z2663,Z2663⟩,⟨Z3837,Z7844,Z3837,Z3837⟩⟩,⟨⟨Z1112,(R (R Z5578 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u121 Z2115 121),Z6384,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),(R (R Z7133 u28 28) u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5026 u56 56) u107 107) u120 120),Z291,Z291⟩,⟨(R u62 Z1520 62),Z5696,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2356 62),(R (R Z6746 u68 68) u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,Z7458,Z3390,Z3390⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5270,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1765,(R Z5794 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6859 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3706,(R Z7729 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R u90 Z910 90),Z5481,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1937,(R Z6032 u74 74),Z1937,Z1937⟩,⟨Z2700,Z6979,Z2700,Z2700⟩,Z3878⟩,⟨⟨(R u20 Z1199 20),(R Z5603 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2164,Z6476,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z7176,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4923⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5208,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5721 u107 107) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R (R Z6782 u68 68) u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z7513 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5292,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1824,(R (R Z5820 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2596,(R Z6882 u68 68),Z2596,Z2596⟩,⟨Z3741,Z7774,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z5512 u96 96) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1972,(R Z6136 u74 74),Z1972,Z1972⟩,⟨Z2772,Z7026,Z2772,Z2772⟩,Z4207⟩,⟨⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2243,(R Z6564 u28 28),Z2243,Z2243⟩,⟨Z3116,(R Z7253 u28 28),Z3116,Z3116⟩,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4984 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1389,Z5653,Z1389,Z1389⟩,⟨Z2279,Z6688,Z2279,Z2279⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7297 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5235 u96 96),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1724,(R Z5754 u107 107),Z1724,Z1724⟩,⟨(R Z2480 u64 64),(R Z6810 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3594,Z7604,Z3594,Z3594⟩⟩,⟨⟨(R u12 Z777 12),Z5429,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1849,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1849,Z1849⟩,⟨Z2643,Z6912,Z2643,Z2643⟩,⟨Z3789,Z7808,Z3789,Z3789⟩⟩,⟨⟨Z1077,(R Z5553 u107 107),Z1077,Z1077⟩,⟨(R (R Z2054 u39 39) u56 56),Z6268,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u57 Z2940 57),(R Z7078 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4455 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5009 u56 56) u120 120),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1485,(R (R Z5676 u107 107) u117 117),Z1485,Z1485⟩,⟨(R Z2319 u61 61),(R (R Z6731 u68 68) u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3333,(R Z7435 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z599,(R (R Z5255 u56 56) u120 120),Z599,Z599⟩,⟨Z1753,(R Z5775 u117 117),Z1753,Z1753⟩,⟨Z2501,(R (R Z6845 u28 28) u68 68),Z2501,Z2501⟩,⟨Z3645,(R (R Z7693 u28 28) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),Z5458,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1895 u39 39),(R Z5984 u68 68),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2668,Z6953,Z2668,Z2668⟩,⟨Z3860,Z7849,Z3860,Z3860⟩⟩,⟨⟨(R Z1127 u94 94),(R Z5588 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6408 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7143 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5032 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u63 Z1560 63),(R Z5703 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2364 62),(R (R Z6754 u28 28) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3437,Z7470,Z3437,Z3437⟩⟩,⟨⟨Z653,(R (R Z5274 u56 56) u120 120),Z653,Z653⟩,⟨(R Z1790 u39 39),(R Z5800 u107 107),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 Z2548 121),(R Z6866 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7746 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z943,(R (R Z5491 u56 56) u120 120),Z943,Z943⟩,⟨Z1950,(R Z6057 u88 88),Z1950,Z1950⟩,⟨(R Z2716 u84 84),(R Z6987 u88 88),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3882⟩,⟨⟨(R u57 Z1254 57),(R (R Z5608 u96 96) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6500 u88 88),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z3048 121),Z7198,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4927⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5215,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),Z5726,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,(R Z6786 u68 68),Z2402,Z2402⟩,⟨Z3510,(R Z7522 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z707 7),Z5296,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1828,(R (R Z5825 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2605,(R Z6888 u74 74),Z2605,Z2605⟩,⟨Z3756,Z7779,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z989 20),(R Z5516 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1976,(R Z6168 u74 74),Z1976,Z1976⟩,⟨(R u62 Z2789 62),(R (R Z7042 u74 74) u88 88),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4227⟩,⟨⟨Z1358,(R (R Z5628 u96 96) u117 117),Z1358,Z1358⟩,⟨Z2247,Z6592,Z2247,Z2247⟩,⟨(R Z3120 u122 122),Z7261,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4988 u56 56) u96 96) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1393,(R (R Z5660 u56 56) u120 120),Z1393,Z1393⟩,⟨(R Z2289 u107 107),Z6708,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7336,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5239 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1735,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1735,Z1735⟩,⟨Z2486,(R Z6816 u68 68),Z2486,Z2486⟩,⟨Z3611,Z7614,Z3611,Z3611⟩⟩,⟨⟨Z811,(R (R Z5434 u96 96) u107 107),Z811,Z811⟩,⟨Z1858,Z5898,Z1858,Z1858⟩,⟨Z2652,(R Z6921 u88 88),Z2652,Z2652⟩,⟨Z3806,Z7824,Z3806,Z3806⟩⟩,⟨⟨Z1088,(R Z5562 u117 117),Z1088,Z1088⟩,⟨(R u103 Z2061 103),Z6292,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2947 57),(R Z7103 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4471⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1496 u94 94),(R Z5683 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2336,(R (R (R Z6737 u68 68) u74 74) u88 88),Z2336,Z2336⟩,⟨Z3372,(R Z7445 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z621,Z5260,Z621,Z621⟩,⟨Z1757,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1757,Z1757⟩,⟨Z2505,(R Z6851 u68 68),Z2505,Z2505⟩,⟨Z3658,(R Z7703 u88 88),Z3658,Z3658⟩⟩,⟨⟨Z864,Z5467,Z864,Z864⟩,⟨(R u103 Z1908 103),(R Z6000 u68 68),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u20 Z2675 20),Z6967,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3864⟩,⟨⟨(R u7 Z1139 7),(R Z5592 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z6432,Z2145,Z2145⟩,⟨Z3018,(R Z7148 u74 74),Z3018,Z3018⟩,(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5037,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5710,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2370,(R Z6759 u68 68),Z2370,Z2370⟩,⟨Z3445,Z7484,Z3445,Z3445⟩⟩,⟨⟨Z663,(R (R Z5281 u107 107) u117 117),Z663,Z663⟩,⟨(R u103 Z1797 103),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2581,(R Z6874 u68 68),Z2581,Z2581⟩,⟨Z3718,(R Z7757 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5496 u56 56) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1957,Z6084,Z1957,Z1957⟩,⟨Z2729,Z7003,Z2729,Z2729⟩,Z3886⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z5612 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2196,(R Z6516 u88 88),Z2196,Z2196⟩,⟨(R (R Z3093 u28 28) u64 64),Z7224,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5220,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),Z5732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u39 39),(R Z6791 u68 68),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3528,Z7539,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5304 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,(R Z5833 u117 117),Z1832,Z1832⟩,⟨(R Z2611 u122 122),(R Z6892 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3762,Z7787,Z3762,Z3762⟩⟩,⟨⟨Z1038,(R (R Z5529 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z6192 u88 88),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u126 Z2816 126),(R Z7046 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R Z1365 u28 28),(R Z5633 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2251 12),Z6628,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7266,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4970 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4976 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1373,(R Z5641 u96 96),Z1373,Z1373⟩,⟨Z2256,Z6656,Z2256,Z2256⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7274,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z5227,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1700 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z6798 u68 68),Z2459,Z2459⟩,⟨Z3572,(R Z7586 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z758,Z5421,Z758,Z758⟩,⟨Z1837,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1837,Z1837⟩,⟨Z2623,(R Z6897 u74 74),Z2623,Z2623⟩,⟨Z3778,Z7792,Z3778,Z3778⟩⟩,⟨⟨Z1049,Z5540,Z1049,Z1049⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6224,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u63 Z2840 63),(R Z7060 u74 74),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4423 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4999 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1455,Z5667,Z1455,Z1455⟩,⟨Z2295,(R Z6718 u68 68),Z2295,Z2295⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7383,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5244 u56 56) u96 96) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1743,(R Z5764 u117 117),Z1743,Z1743⟩,⟨Z2491,(R (R Z6835 u68 68) u88 88),Z2491,Z2491⟩,⟨Z3617,(R Z7639 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5439 u96 96) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1869 u68 68),(R Z5956 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2660,Z6926,Z2660,Z2660⟩,⟨Z3830,Z7830,Z3830,Z3830⟩⟩,⟨⟨Z1102,(R (R Z5574 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R (R Z7124 u74 74) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4523⟩⟩,⟨⟨⟨Z268,(R Z5022 u107 107),Z268,Z268⟩,⟨(R u62 Z1510 62),Z5691,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2348,(R (R Z6743 u68 68) u74 74),Z2348,Z2348⟩,⟨Z3385,(R Z7451 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z644,Z5266,Z644,Z644⟩,⟨Z1762,(R Z5791 u107 107),Z1762,Z1762⟩,⟨(R u57 Z2515 57),(R Z6856 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,(R Z7716 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5477 u107 107) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,(R Z6020 u68 68),Z1928,Z1928⟩,⟨(R u20 Z2686 20),Z6976,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3875⟩,⟨⟨(R u7 Z1149 7),(R (R Z5599 u96 96) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,Z6460,Z2159,Z2159⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7165 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5048 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1614,(R Z5717 u107 107),Z1614,Z1614⟩,⟨(R u126 Z2386 126),(R Z6767 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,Z7499,Z3454,Z3454⟩⟩,⟨⟨Z680,(R Z5288 u117 117),Z680,Z680⟩,⟨Z1821,Z5817,Z1821,Z1821⟩,⟨Z2589,(R Z6879 u68 68),Z2589,Z2589⟩,⟨Z3737,Z7769,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z974 20),(R Z5509 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1966,(R Z6120 u74 74),Z1966,Z1966⟩,⟨(R Z2741 u61 61),Z7022,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4091⟩,⟨⟨(R u121 Z1280 121),(R (R Z5618 u96 96) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z6544 u28 28),Z2212,Z2212⟩,⟨Z3106,(R Z7244 u88 88),Z3106,Z3106⟩,(R Z4953 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4981 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1377,(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),Z1377,Z1377⟩,⟨(R u12 Z2260 12),Z6680,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3201 126),Z7285,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z519,(R Z5231 u117 117),Z519,Z519⟩,⟨Z1712,(R Z5748 u117 117),Z1712,Z1712⟩,⟨(R Z2475 u64 64),(R (R Z6807 u68 68) u88 88),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,Z7598,Z3579,Z3579⟩⟩,⟨⟨Z774,Z5426,Z774,Z774⟩,⟨Z1845,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1845,Z1845⟩,⟨Z2637,Z6905,Z2637,Z2637⟩,⟨Z3784,Z7798,Z3784,Z3784⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5548 u56 56) u120 120),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2041,(R Z6252 u88 88),Z2041,Z2041⟩,⟨(R u57 Z2936 57),(R (R Z7072 u28 28) u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5005,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1470 u61 61),(R Z5672 u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2313,(R Z6725 u68 68),Z2313,Z2313⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5250,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1750,(R Z5770 u117 117),Z1750,Z1750⟩,⟨Z2498,(R (R Z6841 u28 28) u68 68),Z2498,Z2498⟩,⟨Z3633,(R (R Z7688 u28 28) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5451 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z5972 u68 68),Z1888,Z1888⟩,⟨Z2664,Z6938,Z2664,Z2664⟩,⟨Z3854,Z7845,Z3854,Z3854⟩⟩,⟨⟨Z1121,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6392,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R (R Z7135 u28 28) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨Z292,(R Z5027 u107 107),Z292,Z292⟩,⟨Z1553,(R (R Z5699 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2358 62),(R Z6749 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z7459,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u69 69),Z5271,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1773,(R Z5796 u107 107),Z1773,Z1773⟩,⟨(R u121 Z2541 121),(R Z6861 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z7732 u88 88),Z3707,Z3707⟩⟩,⟨⟨(R Z913 u84 84),Z5482,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1942,Z6048,Z1942,Z1942⟩,⟨Z2706,Z6981,Z2706,Z2706⟩,Z3879⟩,⟨⟨(R Z1206 u56 56),(R (R Z5604 u96 96) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2173,Z6484,Z2173,Z2173⟩,⟨(R u57 Z3033 57),(R Z7191 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5209 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5722 u56 56) u107 107) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,(R Z7515 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z702 u94 94),Z5293,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1825,Z5821,Z1825,Z1825⟩,⟨Z2598,(R Z6883 u68 68),Z2598,Z2598⟩,⟨Z3742,Z7775,Z3742,Z3742⟩⟩,⟨⟨(R u20 Z982 20),(R Z5513 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1973,(R Z6144 u74 74),Z1973,Z1973⟩,⟨(R u62 Z2777 62),Z7032,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4215⟩,⟨⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5623 u96 96) u107 107),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2244,Z6576,Z2244,Z2244⟩,⟨Z3117,(R Z7254 u28 28),Z3117,Z3117⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4985 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1390,Z5655,Z1390,Z1390⟩,⟨Z2280,Z6689,Z2280,Z2280⟩,⟨(R u63 Z3229 63),Z7299,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5236 u96 96),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1726,(R Z5755 u107 107),Z1726,Z1726⟩,⟨Z2482,(R Z6811 u68 68),Z2482,Z2482⟩,⟨Z3595,Z7605,Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R Z5431 u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨Z1852,(R (R Z5866 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2646,Z6918,Z2646,Z2646⟩,⟨Z3801,Z7810,Z3801,Z3801⟩⟩,⟨⟨Z1078,(R Z5557 u107 107),Z1078,Z1078⟩,⟨(R (R Z2055 u39 39) u56 56),Z6272,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z2941 57),(R Z7080 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4459 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5010,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1487,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1487,Z1487⟩,⟨(R Z2320 u61 61),(R (R Z6732 u68 68) u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3337,(R Z7441 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z609,Z5256,Z609,Z609⟩,⟨Z1754,(R (R Z5776 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2502,(R (R Z6846 u28 28) u68 68),Z2502,Z2502⟩,⟨Z3649,(R (R Z7695 u28 28) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5461 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u39 39),(R (R Z5988 u68 68) u88 88),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2669,Z6955,Z2669,Z2669⟩,⟨Z3861,Z7850,Z3861,Z3861⟩⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R (R Z5589 u96 96) u107 107),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2131 u107 107),Z6416,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7144 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4623⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5033 u56 56) u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u63 Z1566 63),(R (R Z5705 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2365 62),(R Z6755 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,Z7472,Z3439,Z3439⟩⟩,⟨⟨Z654,(R Z5277 u107 107),Z654,Z654⟩,⟨(R Z1791 u39 39),(R (R Z5803 u107 107) u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2556 u117 117),(R Z6867 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,(R Z7749 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z958,Z5492,Z958,Z958⟩,⟨Z1951,(R Z6060 u88 88),Z1951,Z1951⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6988 u88 88),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3883⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z5609 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6508 u88 88),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z3059 121),Z7200,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u1 Z404 1),Z5216,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1668 1),(R Z5728 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2404 63),(R Z6788 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,Z7535,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z5299 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,Z5826,Z1829,Z1829⟩,⟨(R Z2607 u122 122),(R Z6889 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3758,Z7780,Z3758,Z3758⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5517 u96 96) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6172,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u62 Z2790 62),(R (R Z7043 u28 28) u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4241 u56 56) u120 120)⟩,⟨⟨(R Z1362 u28 28),(R (R (R Z5629 u56 56) u96 96) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2248,Z6597,Z2248,Z2248⟩,⟨(R Z3121 u122 122),Z7262,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4989 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1424 90),Z5661,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6713 u68 68) u74 74),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7337,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5240 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1736,(R Z5759 u107 107),Z1736,Z1736⟩,⟨Z2487,(R (R (R Z6829 u28 28) u68 68) u88 88),Z2487,Z2487⟩,⟨Z3613,Z7623,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R Z5435 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,Z5918,Z1861,Z1861⟩,⟨Z2655,(R Z6922 u28 28),Z2655,Z2655⟩,⟨Z3808,Z7825,Z3808,Z3808⟩⟩,⟨⟨Z1098,(R (R Z5563 u56 56) u120 120),Z1098,Z1098⟩,⟨Z2067,Z6304,Z2067,Z2067⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7105 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4475⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5015,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1497 u94 94),(R (R Z5684 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,(R (R (R Z6738 u28 28) u68 68) u74 74),Z2342,Z2342⟩,⟨Z3376,(R Z7446 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z625,Z5261,Z625,Z625⟩,⟨Z1758,(R Z5784 u117 117),Z1758,Z1758⟩,⟨Z2506,(R Z6852 u68 68),Z2506,Z2506⟩,⟨Z3663,(R Z7704 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5470 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6004 u68 68),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u20 Z2676 20),Z6969,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3866⟩,⟨⟨(R u7 Z1143 7),(R (R Z5594 u96 96) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2147,Z6440,Z2147,Z2147⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7150 u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5038 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z5711,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u126 Z2377 126),(R Z6760 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z7490 u88 88),Z3446,Z3446⟩⟩,⟨⟨Z667,(R (R (R Z5282 u56 56) u107 107) u120 120),Z667,Z667⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5809 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2582,(R Z6875 u68 68),Z2582,Z2582⟩,⟨Z3719,(R Z7761 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5497,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1960,Z6100,Z1960,Z1960⟩,⟨Z2732,Z7008,Z2732,Z2732⟩,Z4063⟩,⟨⟨(R u121 Z1274 121),(R (R Z5613 u96 96) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z6521 u88 88),Z2198,Z2198⟩,⟨(R (R Z3094 u28 28) u64 64),Z7225,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5222 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R Z5734 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 Z2429 103),(R Z6793 u68 68),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3530,(R (R Z7578 u28 28) u88 88),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R (R Z5835 u56 56) u120 120),Z1833,Z1833⟩,⟨(R Z2612 u122 122),(R Z6893 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3763,Z7788,Z3763,Z3763⟩⟩,⟨⟨Z1041,Z5534,Z1041,Z1041⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6200,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u126 Z2818 126),(R Z7049 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z1366 u28 28),(R (R Z5634 u96 96) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2252 12),Z6632,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 Z3189 62),Z7267,(R u62 Z3189 62),(R u62 Z3189 62)⟩,Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4977,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1374,(R (R Z5643 u96 96) u117 117),Z1374,Z1374⟩,⟨(R u12 Z2257 12),Z6661,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3195 126),Z7275,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z455 12),Z5228,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u65 Z1701 65),Z5741,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z6799 u68 68),Z2461,Z2461⟩,⟨Z3574,(R Z7588 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z765 12),(R Z5422 u107 107),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1838,(R Z5848 u117 117),Z1838,Z1838⟩,⟨Z2632,(R Z6898 u74 74),Z2632,Z2632⟩,⟨Z3780,Z7793,Z3780,Z3780⟩⟩,⟨⟨Z1054,Z5543,Z1054,Z1054⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6232,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R (R Z2848 u39 39) u56 56),(R Z7061 u74 74),(R (R Z2848 u39 39) u56 56),(R (R Z2848 u39 39) u56 56)⟩,(R Z4429 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1461,(R Z5668 u117 117),Z1461,Z1461⟩,⟨Z2302,(R Z6719 u68 68),Z2302,Z2302⟩,⟨Z3318,Z7384,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z561 12),(R Z5245 u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1744,(R (R Z5765 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2493,(R (R Z6837 u68 68) u88 88),Z2493,Z2493⟩,⟨Z3618,(R Z7650 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5440 u56 56) u96 96) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u68 68),(R (R Z5960 u68 68) u74 74),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2661,Z6929,Z2661,Z2661⟩,⟨Z3833,Z7832,Z3833,Z3833⟩⟩,⟨⟨Z1108,Z5575,Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z6360 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R (R Z7126 u74 74) u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4527⟩⟩,⟨⟨⟨Z270,(R Z5023 u107 107),Z270,Z270⟩,⟨(R u62 Z1515 62),Z5693,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2351 62),(R (R Z6744 u68 68) u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z7456,Z3386,Z3386⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5268 u107 107),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1763,(R (R Z5792 u107 107) u117 117),Z1763,Z1763⟩,⟨(R u57 Z2516 57),(R Z6857 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3690,(R Z7725 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5478 u56 56) u107 107) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1929,(R Z6024 u68 68),Z1929,Z1929⟩,⟨Z2694,Z6977,Z2694,Z2694⟩,Z3876⟩,⟨⟨(R u20 Z1187 20),(R Z5600 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2161,Z6468,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7168 u74 74),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5718 u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6773 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,Z7508,Z3455,Z3455⟩⟩,⟨⟨Z693,(R (R Z5289 u56 56) u120 120),Z693,Z693⟩,⟨Z1822,Z5818,Z1822,Z1822⟩,⟨Z2590,(R Z6880 u68 68),Z2590,Z2590⟩,⟨Z3738,Z7771,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z976 20),(R Z5510 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1969,(R Z6124 u74 74),Z1969,Z1969⟩,⟨(R Z2744 u61 61),Z7023,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u90 Z1316 90),(R (R Z5619 u96 96) u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2213,(R Z6548 u28 28),Z2213,Z2213⟩,⟨Z3107,(R Z7246 u88 88),Z3107,Z3107⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4982 u96 96) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1384,(R (R Z5648 u96 96) u117 117),Z1384,Z1384⟩,⟨(R u12 Z2261 12),Z6684,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3202 126),Z7287,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z5232 u56 56) u120 120),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1720,(R (R Z5750 u56 56) u120 120),Z1720,Z1720⟩,⟨(R Z2477 u64 64),(R (R Z6808 u28 28) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,Z7602,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z775 12),(R Z5427 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1846,(R Z5858 u117 117),Z1846,Z1846⟩,⟨Z2640,Z6909,Z2640,Z2640⟩,⟨Z3786,Z7799,Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5551 u107 107),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2052 u39 39),(R Z6256 u28 28),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2937 57),(R Z7074 u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1471 u61 61),(R Z5673 u107 107),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2316 u61 61),(R Z6726 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3327,Z7421,Z3327,Z3327⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5251,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1751,(R (R Z5771 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2499,(R (R Z6843 u28 28) u68 68),Z2499,Z2499⟩,⟨Z3635,(R (R Z7689 u28 28) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),Z5456,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u39 39),(R Z5976 u68 68),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2665,Z6939,Z2665,Z2665⟩,⟨Z3858,Z7846,Z3858,Z3858⟩⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R (R Z5584 u56 56) u120 120),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z6400,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),(R Z7141 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z293,Z5029,Z293,Z293⟩,⟨Z1554,Z5700,Z1554,Z1554⟩,⟨(R u62 Z2360 62),(R Z6751 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z7464,Z3430,Z3430⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5272,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1787 u39 39),(R (R Z5798 u107 107) u117 117),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2542 121),(R Z6864 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,(R Z7739 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5485 u56 56) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1945,Z6052,Z1945,Z1945⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6982 u28 28) u88 88),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3880⟩,⟨⟨Z1235,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1235,Z1235⟩,⟨(R Z2183 u122 122),Z6492,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3034 57),(R Z7192 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4925⟩⟩,⟨⟨⟨Z387,Z5211,Z387,Z387⟩,⟨Z1659,(R Z5723 u107 107),Z1659,Z1659⟩,⟨(R u126 Z2394 126),(R Z6784 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z7518 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5294 u117 117),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1826,Z5823,Z1826,Z1826⟩,⟨Z2599,(R Z6884 u74 74),Z2599,Z2599⟩,⟨Z3752,Z7777,Z3752,Z3752⟩⟩,⟨⟨(R u20 Z983 20),(R Z5514 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1974,(R Z6148 u74 74),Z1974,Z1974⟩,⟨(R u62 Z2780 62),Z7033,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4219 u107 107)⟩,⟨⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5625 u96 96),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2245,Z6580,Z2245,Z2245⟩,⟨(R Z3118 u122 122),(R Z7255 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4986 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1391,Z5656,Z1391,Z1391⟩,⟨Z2282,Z6696,Z2282,Z2282⟩,⟨(R u63 Z3230 63),Z7300,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5237 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1729,(R Z5756 u107 107),Z1729,Z1729⟩,⟨Z2484,(R Z6813 u68 68),Z2484,Z2484⟩,⟨Z3596,Z7607,Z3596,Z3596⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R Z5432 u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨Z1855,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1855,Z1855⟩,⟨Z2647,Z6919,Z2647,Z2647⟩,⟨Z3803,Z7813,Z3803,Z3803⟩⟩,⟨⟨Z1079,Z5559,Z1079,Z1079⟩,⟨(R u103 Z2057 103),Z6276,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2945 57),(R (R Z7096 u74 74) u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5012 u107 107),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1490,(R Z5678 u107 107),Z1490,Z1490⟩,⟨(R Z2321 u61 61),(R (R Z6733 u68 68) u74 74),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,(R Z7442 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z615,Z5258,Z615,Z615⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨Z2503,(R Z6848 u68 68),Z2503,Z2503⟩,⟨Z3651,(R (R Z7696 u28 28) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),Z5465,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 Z1899 103),(R (R Z5992 u28 28) u68 68),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u20 Z2670 20),(R Z6960 u88 88),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3862,Z7851,Z3862,Z3862⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5590 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6424,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7146 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4627⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5034,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u63 Z1569 63),(R Z5708 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2367 62),(R Z6756 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z7481,Z3441,Z3441⟩⟩,⟨⟨Z656,(R Z5278 u107 107),Z656,Z656⟩,⟨(R u103 Z1792 103),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2560,(R Z6868 u68 68),Z2560,Z2560⟩,⟨Z3715,(R Z7750 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5494,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1954,Z6068,Z1954,Z1954⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6990 u88 88),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3884⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z5610 u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6509 u88 88),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩,Z4929⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z5218 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1672 1),(R (R Z5729 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2407 63),(R Z6789 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3524,Z7537,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5300 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1830,(R (R Z5829 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2608 u122 122),(R (R Z6890 u74 74) u88 88),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3759,Z7781,Z3759,Z3759⟩⟩,⟨⟨Z1023,(R (R (R Z5518 u56 56) u96 96) u120 120),Z1023,Z1023⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6176,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u62 Z2792 62),(R Z7044 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4331⟩,⟨⟨(R Z1363 u28 28),(R Z5630 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2249 12),Z6600,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3123 u122 122),Z7263,(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5663 u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6715 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7338,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5241 u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1739,Z5761,Z1739,Z1739⟩,⟨Z2488,(R (R Z6830 u68 68) u88 88),Z2488,Z2488⟩,⟨Z3614,Z7627,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z819 1),(R Z5436 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1866 u68 68),Z5926,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2657,Z6923,Z2657,Z2657⟩,⟨Z3809,Z7826,Z3809,Z3809⟩⟩,⟨⟨Z1099,Z5566,Z1099,Z1099⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6308 u88 88),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u121 Z2954 121),(R Z7112 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4491⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1498 u94 94),Z5685,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2344,(R (R Z6739 u68 68) u74 74),Z2344,Z2344⟩,⟨Z3378,(R Z7448 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z631,Z5262,Z631,Z631⟩,⟨Z1759,(R (R Z5786 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2507,(R Z6853 u68 68),Z2507,Z2507⟩,⟨Z3675,(R Z7705 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u90 Z895 90),(R Z5473 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,(R Z6008 u68 68),Z1924,Z1924⟩,⟨Z2680,Z6973,Z2680,Z2680⟩,Z3868⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z5595 u56 56) u96 96) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6448,Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z7154 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5039 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z5713 u117 117),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u126 Z2380 126),(R Z6761 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z7491 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z675,(R Z5283 u107 107),Z675,Z675⟩,⟨Z1818,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1818,Z1818⟩,⟨Z2584,(R Z6876 u68 68),Z2584,Z2584⟩,⟨Z3722,(R Z7764 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5500 u56 56) u120 120),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1961,(R Z6104 u74 74),Z1961,Z1961⟩,⟨Z2735,Z7010,Z2735,Z2735⟩,Z4067⟩,⟨⟨(R u121 Z1276 121),(R (R (R Z5614 u56 56) u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,(R Z6524 u88 88),Z2200,Z2200⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7238 u28 28) u88 88),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5224,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R (R Z5735 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R Z6795 u68 68) u88 88),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3531,(R Z7579 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R Z5308 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R (R Z5840 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2613,(R Z6894 u74 74),Z2613,Z2613⟩,⟨Z3764,Z7789,Z3764,Z3764⟩⟩,⟨⟨Z1044,Z5535,Z1044,Z1044⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6208,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7051 u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4391⟩,⟨⟨Z1368,(R (R (R Z5635 u56 56) u96 96) u120 120),Z1368,Z1368⟩,⟨Z2253,Z6636,Z2253,Z2253⟩,⟨(R u62 Z3191 62),Z7268,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27654 ok27654)
