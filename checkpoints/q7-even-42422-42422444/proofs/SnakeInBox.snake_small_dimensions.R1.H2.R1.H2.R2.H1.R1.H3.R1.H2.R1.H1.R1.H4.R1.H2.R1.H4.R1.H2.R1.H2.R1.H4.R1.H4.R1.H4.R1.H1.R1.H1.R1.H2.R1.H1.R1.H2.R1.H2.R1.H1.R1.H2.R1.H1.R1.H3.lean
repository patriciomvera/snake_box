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
private def s34577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 1044936279760633894) (lf 57349)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1008918473831350348) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497435301) (lf 828755799320117260) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835717) (lf 3506553) (lf 8781541996272953114686) (lf 112711552835717)) (node (lf 4362477613) (lf 136350985551916) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 136354072559706) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742821) (lf 855775192826560532) (lf 7315742821) (lf 7315742821))) (node (node (lf 5972959253) (lf 136347495432199) (lf 5972959253) (lf 5972959253)) (node (lf 1126004372998078634) (lf 102261695447098) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288983) (lf 1130494776672829472) (lf 6510288983) (lf 6510288983)) (node (lf 141303956299961) (lf 7969786155846221561878) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1318945) (lf 7822257242551085383708) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 14630469696) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832803997) (lf 1130525566756962392) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 7969786161343779700768) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3490135) (lf 7969786166841337839658) (lf 1335435)) (node (lf 26941055131685) (lf 981879282807078956) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1117009263874195540) (lf 1679437) (lf 1679437)) (node (lf 131407277777123) (lf 7453340366678639755276) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3506559) (lf 8191327254005001420868) (lf 1433759)) (node (lf 12550856883) (lf 100061330014262) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 137999045009434) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040902862) (lf 909831583300042772) (lf 16040902862) (lf 16040902862))) (node (node (lf 120409073885339) (lf 14227767307) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 981886979388653626) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762026697) (lf 1130500274633703462) (lf 136903762026697) (lf 136903762026697)) (node (lf 761917) (lf 7674728322658879438870) (lf 761917) (lf 761917))) (node (node (lf 123156108116112) (lf 10469507100) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412634141899923931268) (lf 8412634141893413404744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610177917086) (lf 936825693675880460) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408169) (lf 8560172043696106668064) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8781505959779352690736) (lf 11074117765)) (node (lf 130304007577765) (lf 8412634126500250615852) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1117009263874359380) (lf 130306155323533) (lf 130306155323533)) (node (lf 8781695141208057757862) (lf 8191327223218675843084) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1450129) (lf 1008900880973791243) (lf 8781650096957661364312) (lf 1450129)) (node (lf 11437512784544503480342) (lf 8486457137089800208438) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 46734814781461) (lf 1130507969470382092) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 1071971067906097172) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736280084) (lf 15033524320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187618913386528) (lf 136351925076026) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765561280206010400794) (lf 855780694075883568) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014103650366) (lf 7305631313796454940698) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 126457663250626) (lf 8265123239698251857992) (lf 126457663250626) (lf 126457663250626)) (node (lf 141302345441489) (lf 6051225687487578062860) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 8781623044573571514400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 614411) (lf 3539307) (lf 1044939579503476798) (lf 614411)) (node (lf 4228243495) (lf 1116987273641639980) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 1117019159478976598) (lf 6375989319) (lf 6375989319)) (node (lf 136904835899593) (lf 936833390257324052) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 945853788618670227) (lf 102261695397895) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 8486529194683838267446) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 1130514567211335702) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 8191075027137100775446) (lf 8121147479) (lf 8121147479))) (node (node (lf 2080595991) (lf 8264916049926136627228) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 981901273039798336) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 1130531062570352702) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 6493992592248802672672) (lf 3293453) (lf 3293453))) (node (node (lf 6912532515) (lf 8486511165991677591580) (lf 6912532515) (lf 6912532515)) (node (lf 14027399367) (lf 8412670172889455689804) (lf 14027399367) (lf 14027399367)) (node (lf 15504023779) (lf 7231844329804901122060) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 8560145024297365651492) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 7674701309857208188966) (lf 155659)) (node (lf 90067113590792198824411146) (lf 7527109346167288709164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 125358016593996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062975421309026468) (lf 7453250294686092181516) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 8191291221909447508030) (lf 7527046280383705464964)) (node (lf 11879694508) (lf 7822257256844736544822) (lf 11879694508) (lf 11879694508)) (node (lf 12396644407632502259728) (lf 126458870415456) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7315693613) (lf 855780690384781332) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269787) (lf 109960491614280) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 8043699252721969889338) (lf 4362575931) (lf 4362575931)) (node (lf 53332287332425) (lf 1130512368859136032) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956054201) (lf 855785094336987158) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 53330676293661) (lf 837755299711893532) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 123152416636992) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338139) (lf 675616911396077580) (lf 6510338139) (lf 6510338139)) (node (lf 3391773) (lf 936849888300892192) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3473755) (lf 855785096081817648) (lf 1597603)) (node (lf 26941055082509) (lf 11543248940) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 981901274113589332) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407277777063) (lf 7453367388276404027404) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 85766202163211) (lf 7969930297422576746566) (lf 1187857)) (node (lf 12550824083) (lf 1035927976698970166) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 138001460928574) (lf 6107603027) (lf 6107603027)) (node (lf 131407076245678) (lf 1044939574134423572) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 8043492070650799079562) (lf 7114244107) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844192430) (lf 8486484160886587736122) (lf 105015844192430) (lf 105015844192430)) (node (lf 136354006204616) (lf 1130517866820010022) (lf 136354006204616) (lf 136354006204616)) (node (lf 2056413) (lf 7969903249436533407766) (lf 2056413) (lf 2056413))) (node (node (lf 3422855203) (lf 8486403079600620503068) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 954873077937373256) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 1071933684510261260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 8560181050895361425440) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3424613) (lf 7969930285327948841008) (lf 319495)) (node (lf 1062946280693907620) (lf 954857684774584364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707800064226900869260) (lf 1035947767908483158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 100064886784054) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1026920777310191670) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 137999044263956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056403) (lf 1071984262045827092) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682651) (lf 15435874315) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570601027) (lf 981894675969933376) (lf 5570601027) (lf 5570601027)) (node (lf 122610245066955) (lf 909823889604427824) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1008916274808094792) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191888) (lf 828747003226963980) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391803) (lf 828753601907441700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1663115) (lf 3482023) (lf 1044943977549987910) (lf 1663115)) (node (lf 11879702695) (lf 119858310889516) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 8486511200076538052698) (lf 14027448519) (lf 14027448519)) (node (lf 136355080077512) (lf 792721498568917012) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1237015) (lf 112159514787904) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 1035927976967716918) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232641372183) (lf 1130493676758532122) (lf 52232641372183) (lf 52232641372183)) (node (lf 974903) (lf 6494001593950499291158) (lf 974903) (lf 974903))) (node (node (lf 6375596055) (lf 94568469331996) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 116555346772032) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241820749) (lf 1130517868967493702) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 828753601639006240) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 125354795368476) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 981896874993303628) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504007331) (lf 7969714092754625363980) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 7969930278730879074340) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 8781505954281794551846) (lf 548883)) (node (lf 102816082665643) (lf 8412553061706957799468) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1117004865827848268) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616103) (lf 8781415867995595816972) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 8781623061066245931070) (lf 81605370723245044590002182)) (node (lf 11879678096) (lf 8412553067204515938358) (lf 11879678096) (lf 11879678096)) (node (lf 123709085573321) (lf 126459138850916) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906480301) (lf 936845484885409812) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590831888008332066826) (lf 112155958018059) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575901) (lf 9150503897146556252218) (lf 4362575901) (lf 4362575901)) (node (lf 5973385289) (lf 1130534359092019232) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315055288) (lf 7305766419586253045782) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 87046201075363972919820304) (lf 918820090991345692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 15435874368) (lf 117111478853765) (lf 117111478853765)) (node (lf 105784551419033653416149022) (lf 747674506507747340) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522845) (lf 7453340377673756033056) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 1071957878195994672) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 8043681230626878980140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 1008922871877861460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143526567) (lf 8191246158425383026700) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 10469212171) (lf 8781623065464292442182) (lf 3288604689)) (node (lf 1458340) (lf 109963377180726) (lf 1458340) (lf 1458340)) (node (lf 14295916739) (lf 137998104690700) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 936857579513495572) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 1026940568519524363) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 123157785346106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 51133398278171) (lf 1130507971483648042) (lf 51133398278171) (lf 51133398278171)) (node (lf 140754267504860) (lf 8560226081394077073430) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3422904355) (lf 8043699236229295472668) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 954873079279550536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944728738600517664) (lf 7010438364923710062604) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 8191264183819008819232) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13422952580) (lf 3424615) (lf 8781623053369664536624) (lf 13422952580)) (node (lf 1433647) (lf 8486457131592242069548) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1026943867054456918) (lf 1695823) (lf 1695823)) (node (lf 8121032807) (lf 855766396733407252) (lf 8121032807) (lf 8121032807))) (node (node (lf 3422724115) (lf 981884783653765174) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669463) (lf 8265123229802647207990) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237843) (lf 138004682096660) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 7010456384819777716246) (lf 1728691) (lf 1728691))) (node (node (lf 990879889489084556) (lf 16644137080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570650179) (lf 954875276826345536) (lf 5570650179) (lf 5570650179)) (node (lf 9224371956933029675210) (lf 999895882152001584) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7969759136447480545306) (lf 3449251) (lf 3449251))) (node (node (lf 15369281699) (lf 10469687324) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 9150611991234194735176) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397715736690848) (lf 7453178237092054122508) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277119) (lf 828759099465662500) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81000833945388945089052676) (lf 3473779) (lf 7305793463174249873470) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 123156845821996) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 8486529214475047567450) (lf 14966972619) (lf 14966972619)) (node (lf 61030076801099) (lf 909815090625380372) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 100066162565266) (lf 119852807749643) (lf 100066162565266) (lf 100066162565266)) (node (lf 11584834534455804051498) (lf 900822184887844922) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103367511405016791359471638) (lf 1130507970409906202) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 7969741119849947774998) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 7527091322972686172188) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 123151745466432) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305051) (lf 999910175803162698) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 8560036935707285307424) (lf 3227927) (lf 3227927))) (node (node (lf 126456052433063) (lf 136349911810076) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270277) (lf 13690912844) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280644) (lf 7453223273088327909388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 7010555472807673069606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 8781587019075087368230) (lf 1204357)) (node (lf 837765199746654346) (lf 900814488306450476) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 1026937269984608340) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 65427854647335) (lf 7969786150348663422988) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 3383707) (lf 7969885260326791331908) (lf 1695889)) (node (lf 1499315) (lf 9150422830154240180278) (lf 1499315) (lf 1499315)) (node (lf 123709085524113) (lf 15435907174) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449960527) (lf 104465953177620) (lf 7449960527) (lf 7449960527))) (node (node (lf 102815008792731) (lf 112159515033676) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 8486457139288823463994) (lf 4362592315) (lf 4362592315)) (node (lf 8120967257) (lf 1130514568150859812) (lf 8120967257) (lf 8120967257)) (node (lf 2056379) (lf 8191210135125922136086) (lf 2056379) (lf 2056379))) (node (node (lf 1008894837821505680) (lf 1008892084880932892) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311429) (lf 16643981376) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008928926708908190) (lf 855760899175251980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 8560145022098342395936) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 7674701315354766327856) (lf 4630814725)) (node (lf 130304007577771) (lf 7822338316140471222316) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 125358553464916) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 7969903243938975268876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 94567328645164) (lf 8781623070961850581072) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 112162400469046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 981901281160872082) (lf 1130494775330652172) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 811059) (lf 972888576092618772) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 1117012563684425818) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221944865) (lf 1035930175990972474) (lf 35738221944865) (lf 35738221944865)) (node (lf 50033349713947) (lf 1130517867088445482) (lf 50033349713947) (lf 50033349713947)) (node (lf 7449862207) (lf 8781695096670051434518) (lf 7449862207) (lf 7449862207))) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 113263121064130) (lf 1026930672914841672) (lf 113263121064130) (lf 113263121064130)) (node (lf 123710025179345) (lf 7674521151578461880332) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 8560226086891635212320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3391851) (lf 891817192172601406) (lf 1138699)) (node (lf 7449485359) (lf 1008900880974135340) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 125351439925334) (lf 7449747535) (lf 7449747535)) (node (lf 13282196222757368004680) (lf 765696601867108372) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013723795) (lf 102260353220619) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8412724203990356328502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118761551708356) (lf 1130496975025029142) (lf 118761551708356) (lf 118761551708356)) (node (lf 958549) (lf 7305631311597431685142) (lf 958549) (lf 958549))) (node (node (lf 2214846491) (lf 7527046286976412385308) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 112157300195392) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 1130512370872401982) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 8560145018799807512602) (lf 3178765) (lf 3178765))) (node (node (lf 15369281669) (lf 981870487788011548) (lf 15369281669) (lf 15369281669)) (node (lf 12101532535098593321028) (lf 136352864600136) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7181475939) (lf 8781343810401557757964) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 1044936279626416164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479126669) (lf 3408249) (lf 7674737351848366751806) (lf 112710479126669)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1035947768177016922) (lf 16040845519) (lf 16040845519)) (node (lf 13355938164705535475754) (lf 855774093314916372) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 100066162565266) (lf 7114063883) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015911276715) (lf 981886979388473402) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 1130525562596212762) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 7231916392896497319958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 136347495612480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 1130525566220091472) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 7231916398394055458848) (lf 3490073) (lf 3490073))) (node (node (lf 7046832167) (lf 8043600165833586163756) (lf 7046832167) (lf 7046832167)) (node (lf 15638077641) (lf 981896876067078220) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076773038304034852) (lf 7453232280287582666764) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457353) (lf 909828290939273254) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 1071957877524906022) (lf 155653)) (node (lf 58827831877675) (lf 9150404810258172526636) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 123158993305676) (lf 58829979639883) (lf 58829979639883)) (node (lf 1062977070778040516) (lf 7010528436916257636364) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 112711552966797) (lf 3539321) (lf 7674755366246876266558) (lf 112711552966797)) (node (lf 4362477585) (lf 837769590544482358) (lf 4362477585) (lf 4362477585)) (node (lf 101553310987325458780586000) (lf 8486529217773582450784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315742797) (lf 1044926379994693652) (lf 7315742797) (lf 7315742797))) (node (node (lf 153937533648916) (lf 136347495432203) (lf 153937533648916) (lf 153937533648916)) (node (lf 1126004372998078618) (lf 12482773050) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526426882121) (lf 1130496975696117792) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456441) (lf 8191147084731138834454) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6509830175) (lf 837755298369716252) (lf 6509830175) (lf 6509830175)) (node (lf 117111747289283) (lf 1117012562409111616) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832738461) (lf 1130531064315183192) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 8191147090228696973344) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3359067) (lf 7969849217236121141290) (lf 1597579)) (node (lf 33538393350187) (lf 1008900880973955116) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921925) (lf 8265123246295321624660) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608643239) (lf 7674701295563557027852) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 3539327) (lf 8560262135479863541828) (lf 1695903)) (node (lf 12282388643) (lf 981884780365217846) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 137999716098084) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040902830) (lf 936853181466918932) (lf 16040902830) (lf 16040902830))) (node (node (lf 120409073901723) (lf 1117009265149542484) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 1008908577555529786) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904298930377) (lf 1130507971215212582) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711431637323710524) (lf 7969885235038023893014) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1335331) (lf 1116978477548437532) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 918844282260521032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 972854491231715340) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 7453376406470775062560) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 7674737344151785357360) (lf 13221601413)) (node (lf 130304007577741) (lf 918828889097732140) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 136353669906516) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076843046387410583718) (lf 8560262104693537964044) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1712273) (lf 11543085063) (lf 1712273) (lf 1712273)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 1130514566540247052) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023635) (lf 999917870841004052) (lf 2023635) (lf 2023635))) (node (node (lf 85837127663781805736280076) (lf 1117015860944044039) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 918844280247222336) (lf 1597507) (lf 1597507)) (node (lf 12765570287405265141786) (lf 1130507971886301232) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 7674566195271317061658) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 981894677043822664) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 6125012663782550487052) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473719) (lf 8560289137286418513952) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155211) (lf 3285391) (lf 909834889216999492) (lf 1155211)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 868438) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093924) (lf 972862187813158932) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5704425491) (lf 102263910383674) (lf 5704425491) (lf 5704425491)) (node (lf 34638710399019) (lf 1026920777712959542) (lf 34638710399019) (lf 34638710399019)) (node (lf 48934106488855) (lf 1130525562327777302) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 8560009908611962896406) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112411) (lf 8412490002516081475612) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1008922871206674496) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 1130534361105285182) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 7969732118148251156512) (lf 3326221) (lf 3326221))) (node (node (lf 6912663591) (lf 1008892085552283676) (lf 6912663591) (lf 6912663591)) (node (lf 128107668906183) (lf 954875278302806092) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369789635) (lf 7305631306099873546252) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 8781505953182282924068) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 7969849215037097885734) (lf 286731)) (node (lf 90068884478223274941366282) (lf 7822257251347178405932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 9150611993433217990732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062977070777794724) (lf 7674611223571009454092) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 8560226103384309628990) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 837769592020877366) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396644407632368042000) (lf 15033253984) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315497005) (lf 882802288551657492) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738724379) (lf 1026930672914726923) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 8265060181606887161914) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769429) (lf 1130514567882424352) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 972878684648833046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4362346513) (lf 102265050841116) (lf 4362346513) (lf 4362346513)) (node (lf 125907840344261) (lf 15033172032) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338135) (lf 693631310173995020) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 972878685319921696) (lf 3440925) (lf 3440925)))) (node (node (node (lf 873787397950750852) (lf 3490139) (lf 882806693846089776) (lf 873787397950750852)) (node (lf 90673421238059478307651620) (lf 1116987273641459756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 119860995244116) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288167) (lf 7453376395475658784780) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731789) (lf 85771235622940) (lf 8560226107782356140102) (lf 2214731789)) (node (lf 12416606373) (lf 100062672191542) (lf 12416606373) (lf 12416606373)) (node (lf 6107619411) (lf 138002266234954) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 1071961172301299732) (lf 958563) (lf 958563))) (node (node (lf 8043618172539944263818) (lf 704523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844192414) (lf 981886980462428218) (lf 105015844192414) (lf 105015844192414)) (node (lf 136354476007624) (lf 1130525563401519142) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105581) (lf 8560199059796312801302) (lf 2105581) (lf 2105581))) (node (node (lf 2886000675) (lf 109961632350236) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 8043735289215570313288) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332689952801) (lf 6124994649384040972300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 8781541979780278698016) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3457381) (lf 8191291214212866113584) (lf 581639)) (node (lf 1062946280693907596) (lf 8043735273822407524396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 119853881704534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500755045) (lf 693636807732150292) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 918834388870463542) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 100062672371766) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 137999446966292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056371) (lf 5903651740395191353366) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 868363) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 1008916274136809536) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 1130514568956166192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 7231889373497756303386) (lf 3318163) (lf 3318163))) (node (node (lf 6778363941) (lf 1008892084881113116) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 123158724870216) (lf 48933703852103) (lf 48933703852103)) (node (lf 8302034753247350751392) (lf 7010456379322219577356) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473723) (lf 7010510435711887654948) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155085) (lf 3359091) (lf 1071965575314260038) (lf 1155085)) (node (lf 12819243183) (lf 9150566939844758159404) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1008926170412744794) (lf 14966989007) (lf 14966989007)) (node (lf 61030211084363) (lf 855771894291628052) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 5838725143) (lf 116553870213127) (lf 5838725143) (lf 5838725143)) (node (lf 34638576115739) (lf 126456051843126) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426780905495) (lf 1130494776270176282) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 828753600967917590) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 14227767360) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1130525565549002822) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 7010510433512864399392) (lf 3260687) (lf 3260687))) (node (node (lf 100067236438178) (lf 1035913683316555804) (lf 100067236438178) (lf 100067236438178)) (node (lf 128107132035269) (lf 1008918473160179788) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876069) (lf 8191075021639542636556) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 8560226089090658467876) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 7674737338654227218470) (lf 548899)) (node (lf 102815948431523) (lf 837764095804915756) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 136353133035596) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 7010555458514021908492) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 3506557) (lf 8560289153779092930622) (lf 1187979)) (node (lf 1466419) (lf 8486340043499488362550) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 15301689444) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307430383788) (lf 972874282441244692) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 85232590957989897477251082) (lf 981896874993221643) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 1130496975964553252) (lf 8120901717) (lf 8120901717)) (node (lf 1121531562716496056) (lf 7453340372176197894166) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123705863954589) (lf 954848888547180572) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 1117019159478976576) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025195727) (lf 765688905285664780) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7674701306558673305632) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 7231979457584931782704) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 8265042159511796252716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 127008828350631) (lf 8560181039900245147660) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 10470121500) (lf 8781623067663315697738) (lf 5436088337)) (node (lf 1507492) (lf 8043699250522946633782) (lf 1507492) (lf 1507492)) (node (lf 14295916691) (lf 1130488178260787212) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 999907975236206612) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 119853881704459) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356260913) (lf 9150593969139103825978) (lf 35738356260913) (lf 35738356260913)) (node (lf 51133398212635) (lf 1130511270018580522) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986864223) (lf 8191327228716233981974) (lf 7986864223) (lf 7986864223))) (node (node (lf 6644129827) (lf 8265060165114212745244) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 116561655005256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600452128) (lf 7231799293808627335180) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 8560199065293870940192) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1638532) (lf 3457383) (lf 8560289146082511536176) (lf 1638532)) (node (lf 3288719403) (lf 954857686116761644) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 123152416637014) (lf 5436465227) (lf 5436465227)) (node (lf 8121032805) (lf 936831191234035732) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812127763) (lf 100064887128118) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 8412697182392592056374) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 1130488178931875862) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126035161941164210) (lf 7969687076654419230742) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 120956816408716) (lf 6862963500321660567580) (lf 120956816408716) (lf 120956816408716)) (node (lf 6644392003) (lf 112155958018112) (lf 6644392003) (lf 6644392003)) (node (lf 9224371956933029675162) (lf 1130525564072607792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 8781415875692177211418) (lf 3514795) (lf 3514795))) (node (node (lf 11611185285) (lf 1116978477548617756) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 126457259802696) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746396616225063072) (lf 7674539165976971395084) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309887) (lf 7010555471708161441828) (lf 3309887) (lf 3309887)))) (node (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 7674728344649111994430) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1026940568922259546) (lf 16040714443) (lf 16040714443)) (node (lf 61030076604459) (lf 936836688792256532) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10604437650) (lf 119856096297024) (lf 10604437650) (lf 10604437650)) (node (lf 11584834534455804051482) (lf 918836583665762362) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 1130512368456482842) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 8191102048734865047574) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966595743) (lf 7822239228152575868956) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021381) (lf 125351037157440) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832853205) (lf 1130525565817438282) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7453250305681208459296) (lf 3277079) (lf 3277079))) (node (node (lf 1035927981531652258) (lf 6863008545114027376684) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012101) (lf 1117004865827684428) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 7969732107153134878732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 855785095410728998) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 8191327237512327004198) (lf 1335429)) (node (lf 837764100167843978) (lf 918828887084367916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982156300426) (lf 1035944469373567060) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 108203214782563847118798918) (lf 855785093665898508) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302667) (lf 3408255) (lf 8560181070686570725444) (lf 1302667)) (node (lf 1532083) (lf 900819985864589366) (lf 1532083) (lf 1532083)) (node (lf 1008921229322191048) (lf 136354877866086) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449960495) (lf 114361557975060) (lf 7449960495) (lf 7449960495))) (node (node (lf 120407194837147) (lf 13690830855) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592311) (lf 954865382698156090) (lf 4362592311) (lf 4362592311)) (node (lf 8120901705) (lf 1130517866685792292) (lf 8120901705) (lf 8120901705)) (node (lf 958557) (lf 8560145016600784257046) (lf 958557) (lf 958557))) (node (node (lf 123156108132508) (lf 1026906483658850332) (lf 123156108132508) (lf 123156108132508)) (node (lf 125908377182341) (lf 7822338331533634011208) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269373598) (lf 882782497342128140) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260711) (lf 7453367399271520305184) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3408225) (lf 7969849220534656024624) (lf 1155205)) (node (lf 95119232770189) (lf 918828887755554860) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 9150611997831264501844) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805189808295) (lf 8191264172823892541452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 8560289163674697580624) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 8043735279319965663286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 1130496974353940492) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 972891874627551252) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 123152416636939) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047702576) (lf 126456320278586) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955625001034) (lf 1130522265135022122) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014640652382) (lf 6272613645666841002010) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15235063971) (lf 9150503880653881835548) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278210) (lf 109958277021768) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 123710025179297) (lf 7969669056758351577100) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326257) (lf 8781587015776552484896) (lf 3326257) (lf 3326257)))) (node (node (node (lf 106507) (lf 3441003) (lf 936853188446388286) (lf 106507)) (node (lf 3154468903) (lf 1026915279752052780) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 15301640278) (lf 5302214727) (lf 5302214727)) (node (lf 136904835916005) (lf 855768595756695572) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 981886979388424203) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8486511180285328752694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960574963908) (lf 1130500273559961622) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023543) (lf 7453205264187376533526) (lf 2023543) (lf 2023543))) (node (node (lf 2214846487) (lf 7822194192156302082076) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 13690830912) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 1130514569895690302) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 8191327230915257237530) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284114751620) (lf 119857237147676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 954875276960628812) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778806339) (lf 6272613637970259607564) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 7231979450987862016036) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 7969885257028256448574) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 126455380754476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 126458467762266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13355929156955920744490) (lf 972867685371379732) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 2214780949) (lf 9329000512) (lf 2214780949) (lf 2214780949)) (node (lf 105015911276699) (lf 1008908577555349562) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401685) (lf 1130531060154433562) (lf 5973401685) (lf 5973401685)) (node (lf 1693419988264583272) (lf 7305703369191469744150) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 1008926169741606976) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101305037) (lf 1071971068376105040) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 7305703374689027883040) (lf 3162395) (lf 3162395))) (node (node (lf 7046832165) (lf 8264961094718503436332) (lf 7046832165) (lf 7046832165)) (node (lf 15638143177) (lf 119860458373196) (lf 15638143177) (lf 15638143177)) (node (lf 128108474425509) (lf 7969741114352389636108) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490121) (lf 936849888703545382) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7231979452087373643814) (lf 286725)) (node (lf 58827831894059) (lf 837764092986343468) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 9150593979034708475980) (lf 58829979607107) (lf 58829979607107)) (node (lf 1062977070778040484) (lf 7231889365801174908940) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 7969903271426765963326) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 7379535399074901999670) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 125359358771296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7315742765) (lf 909820588183601172) (lf 7315742765) (lf 7315742765))) (node (node (lf 153937533730838) (lf 918844280247222283) (lf 153937533730838) (lf 153937533730838)) (node (lf 1126004372998013082) (lf 1116994970222854202) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973401673) (lf 1130500274231050272) (lf 5973401673) (lf 5973401673)) (node (lf 136905775325369) (lf 8560081966206000955414) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4362346525) (lf 8043618171436002656284) (lf 4362346525) (lf 4362346525)) (node (lf 125907840311491) (lf 1026943867054456896) (lf 125907840311491) (lf 125907840311491)) (node (lf 1826911) (lf 1130534363252768862) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8560081971703559094304) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 3391835) (lf 7969903260431649685546) (lf 1335443)) (node (lf 26941055131661) (lf 1026915279751872556) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140427) (lf 8412697198885266473044) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805726957799) (lf 7969849200743446724620) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695919) (lf 819740897712504843) (lf 7969903275824812474438) (lf 1695919)) (node (lf 12282388627) (lf 1008906378532094006) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 138000118751274) (lf 1728595) (lf 1728595)) (node (lf 16040706222) (lf 972881979022753812) (lf 16040706222) (lf 16040706222))) (node (node (lf 120409073868947) (lf 123151745466379) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 1116994970223034426) (lf 105015911309471) (lf 105015911309471)) (node (lf 123159866671304) (lf 1130512369261789222) (lf 123159866671304) (lf 123159866671304)) (node (lf 2105595) (lf 8560181045397803286550) (lf 2105595) (lf 2105595))) (node (node (lf 2617548835) (lf 8265042150715703230492) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 112163608428616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690051105) (lf 999876089398591500) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457321) (lf 7674737335355692335136) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 7969885249331675054128) (lf 13221798021)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1008926169741606998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 8781623033578455236620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 11543863340) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 981884780365398070) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1130525561656688652) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 1044953867785797652) (lf 2023603) (lf 2023603))) (node (node (lf 85837127663780156267462668) (lf 15301640199) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 954873077803057216) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350219) (lf 1130511270421233712) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249009888) (lf 7969714100451206758426) (lf 17249009888) (lf 17249009888))) (node (node (lf 15235113123) (lf 954848890023739420) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 119860189937736) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441441) (lf 6272586616372495335436) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522871) (lf 8781650066171335786528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1269899) (lf 3309935) (lf 999906881764573252) (lf 1269899)) (node (lf 7449600047) (lf 8412697176895033917484) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 16643981398) (lf 7449862223) (lf 7449862223)) (node (lf 128108541542600) (lf 747685501624123412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5704491029) (lf 12482723851) (lf 5704491029) (lf 5704491029)) (node (lf 34638710399003) (lf 125356540198966) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232641470535) (lf 1130534358420930582) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 8781370837496880168982) (lf 974951) (lf 974951))) (node (node (lf 6375596059) (lf 8486276978811053899804) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1026937269984591936) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 1130514570298343492) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 8560027928508030550048) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 123155772080156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 116561923440716) (lf 14564270279) (lf 14564270279)) (node (lf 15369789603) (lf 7453205258689818394636) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7969876235535350530084) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 8191210143922015158310) (lf 548875)) (node (lf 90068884532267570048622602) (lf 837764094462738476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 126457528238156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 7969759128750899150860) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3416479) (lf 8191327250706466537534) (lf 253969)) (node (lf 97318457409680) (lf 8043618185729653817398) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 1117015860944126048) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906676941) (lf 891809487940616212) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738740763) (lf 13422362631) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 918836585679126586) (lf 4094124061) (lf 4094124061)) (node (lf 6510288981) (lf 1130517866417356832) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315186392) (lf 1044936278686892054) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6509830161) (lf 9150422815860589019164) (lf 6509830161) (lf 6509830161)) (node (lf 112713432342661) (lf 15301640256) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087639) (lf 720652908340871180) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 1044936279357980704) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3539291) (lf 972878686393663536) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 7527172396562072010796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 9150566961834990714964) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608413863) (lf 7674737324360576057356) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 918820090991050763) (lf 8781587036667273412678) (lf 3288473613)) (node (lf 12349489316) (lf 12214337590) (lf 12349489316) (lf 12349489316)) (node (lf 102157552558725185994768402) (lf 138003608412254) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 958547) (lf 936856480001851412) (lf 958547) (lf 958547))) (node (node (lf 8043618171440365453450) (lf 1008926169741606923) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844126878) (lf 119859250413626) (lf 105015844126878) (lf 105015844126878)) (node (lf 1794139) (lf 1130534359494672422) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 7969930271034297679894) (lf 2105565) (lf 2105565))) (node (node (lf 3422871587) (lf 7822338307344378200092) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 8265096218100487585864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 6272568601973985820684) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326251) (lf 7674755349754201849888) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1179780) (lf 3506533) (lf 8191327243009885143088) (lf 1179780)) (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 14630469718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731273498697) (lf 720658405899026452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 954863182198259723) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 12214517814) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 137999715434516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 6272586621870053474326) (lf 1859795) (lf 1859795))) (node (node (lf 87971467575436) (lf 1138794) (lf 87971467575436) (lf 87971467575436)) (node (lf 5570617411) (lf 109958276907072) (lf 5570617411) (lf 5570617411)) (node (lf 122610245001371) (lf 1130517867491098672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 7305676349792728727578) (lf 3326211) (lf 3326211))) (node (node (lf 11611185315) (lf 1026906483659030556) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874311) (lf 9150593976835685220424) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445746397716005191840) (lf 7231817308207136849932) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522875) (lf 7010528450110397169700) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42334217805837) (lf 3391859) (lf 1044949475108126800) (lf 42334217805837)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 123159932829786) (lf 16040730831) (lf 16040730831)) (node (lf 61030211084331) (lf 882793492458504212) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5838921751) (lf 116553870213131) (lf 5838921751) (lf 5838921751)) (node (lf 34638576050203) (lf 12214681654) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151174) (lf 1130496975293464602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 7010510428015306260502) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829787) (lf 6863008536317934354460) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 1117009263874179136) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 1130534361642156102) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 7674593220167616217120) (lf 3293455) (lf 3293455))) (node (node (lf 126455515504802) (lf 126454307012636) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399365) (lf 1026932871938097228) (lf 14027399365) (lf 14027399365)) (node (lf 59930162520133) (lf 8560009903114404757516) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162439) (lf 828755801064947750) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7969930279830390702118) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 981901273039814740) (lf 120410416439491) (lf 120410416439491)) (node (lf 56631493189671) (lf 7305703363693911605260) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3539325) (lf 8781695118660283990078) (lf 1302673)) (node (lf 3959873587) (lf 837769593363054646) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1117018059967381604) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 1044931877552914452) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897410068490) (lf 981896878281670732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 8265096210403906191418) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 1130500274499485732) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058409375531192) (lf 7674701301061115166742) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 123705863938193) (lf 85767678853148) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 868416) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195679) (lf 792710503452540940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 7969849211738563002400) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7305766433879904206896) (lf 2483200005)) (node (lf 97318390292645) (lf 900814490588217388) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726941383) (lf 8781541968785162420236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 819749693805658123) (lf 8191327260602071187536) (lf 5436219409)) (node (lf 1499191) (lf 8265060179407863906358) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 1130491476795719692) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1071965570347876372) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 119856096428122) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356260897) (lf 125356808634426) (lf 35738356260897) (lf 35738356260897)) (node (lf 52232909905995) (lf 1130512369530224682) (lf 52232909905995) (lf 52232909905995)) (node (lf 7986864191) (lf 8560262110191096102934) (lf 7986864191) (lf 7986864191))) (node (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 9150539933640156676168) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944727638820388896) (lf 7305586270103599759372) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 7969930276531855818784) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1638544) (lf 3309929) (lf 8781695110963702595632) (lf 1638544)) (node (lf 3288719399) (lf 116559775957036) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 15033172054) (lf 5436465223) (lf 5436465223)) (node (lf 7047258185) (lf 999881586956746772) (lf 7047258185) (lf 7047258185))) (node (node (lf 5570256915) (lf 102263910039610) (lf 5570256915) (lf 5570256915)) (node (lf 135801968320663) (lf 8486484158687564480566) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 1130491477466808342) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 991349) (lf 6493974572352735019030) (lf 991349) (lf 991349))) (node (node (lf 120957017759884) (lf 774704902110019612) (lf 120957017759884) (lf 120957017759884)) (node (lf 13356277955) (lf 981896874993221696) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029609626) (lf 1130534360165761072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 7010555466210603302938) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 8265123215508996046876) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 13422641224) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859683) (lf 7969687071156861091852) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7969786163542802956324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 7969876249829001691198) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 1026915280154820652) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 125358956118106) (lf 14966972615) (lf 14966972615)) (node (lf 58830516477995) (lf 972865486348091412) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12215050386) (lf 123151745286155) (lf 12215050386) (lf 12215050386)) (node (lf 11584834534455803985946) (lf 954865381221597242) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348821) (lf 1130514567479771162) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 8560036930209727168534) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579287) (lf 8264961085922410414108) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 7114244160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853197) (lf 1130534361910591562) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7674611234566125731872) (lf 3293463) (lf 3293463))) (node (node (lf 3288653861) (lf 819749694476828716) (lf 3288653861) (lf 3288653861)) (node (lf 128107668971721) (lf 8265123241897275113548) (lf 128107668971721) (lf 128107668971721)) (node (lf 107598678058756990325784612) (lf 828753600296828940) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293511) (lf 882806693175001126) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 828759099868315690) (lf 1597573)) (node (lf 837765199679471754) (lf 954857684640202796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981896882577490058) (lf 116555346788436) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108203214782563847118798886) (lf 7231979437793722482700) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433739) (lf 3441023) (lf 7969930296323065118788) (lf 1433739)) (node (lf 1466531) (lf 918834384642506806) (lf 1466531) (lf 1466531)) (node (lf 941365585509941392) (lf 16643981418) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449927759) (lf 882809985133166612) (lf 7449927759) (lf 7449927759))) (node (node (lf 102814874558611) (lf 13690830859) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 116560715481146) (lf 4228341815) (lf 4228341815)) (node (lf 123709622493385) (lf 1130534359360454692) (lf 123709622493385) (lf 123709622493385)) (node (lf 893021) (lf 8781505945485701529622) (lf 893021) (lf 893021))) (node (node (lf 1008894837821505680) (lf 1035913683047809052) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167502018) (lf 8043699260418551283784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926708908190) (lf 891789696731086860) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 7674728328156437577760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3440993) (lf 8191210149419573297200) (lf 1351813)) (node (lf 130303739125925) (lf 8043699245025388494892) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 126458065109076) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394310) (lf 8560199054298754662412) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 94563771711499) (lf 8781695128555888640080) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 8265096208204882935862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972369477) (lf 792710508083281932) (lf 48933972369477) (lf 48933972369477)) (node (lf 13651122103079349665842) (lf 999913472794427412) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 33537319477261) (lf 123154631311456) (lf 33537319477261) (lf 33537319477261)) (node (lf 1441187619047702560) (lf 12483117114) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765570287955625000986) (lf 1130525563669954602) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652350) (lf 7010483408616565243930) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11476983971) (lf 8043735265026314502172) (lf 11476983971) (lf 11476983971)) (node (lf 126457260597442) (lf 13422477384) (lf 126457260597442) (lf 126457260597442)) (node (lf 123710025113761) (lf 8559964867118130970636) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 8191327234213792120864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 221195) (lf 3457387) (lf 972881985465417790) (lf 221195)) (node (lf 4228243499) (lf 94565114232876) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1117018059967332438) (lf 6375989323) (lf 6375989323)) (node (lf 128108608659657) (lf 882790193923571732) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013756563) (lf 981886982677020730) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 120960776315076) (lf 1130507970141470742) (lf 120960776315076) (lf 120960776315076)) (node (lf 991351) (lf 7674566193072293806102) (lf 991351) (lf 991351))) (node (node (lf 4228128799) (lf 774704903586414620) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1117004865827602496) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 1130517868430622782) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 8560262112390119358490) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 8043735291414593568844) (lf 13490512069) (lf 13490512069)) (node (lf 6778806307) (lf 6493974566855176880140) (lf 6778806307) (lf 6778806307)) (node (lf 3473729) (lf 7674701308757696561188) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 8191246185913173721150) (lf 95118293049477)) (node (lf 1450033) (lf 11543593004) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 14630600794) (lf 1712209) (lf 1712209)) (node (lf 13355938164155175485482) (lf 792724797103849492) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5972877333) (lf 524299) (lf 5972877333) (lf 5972877333)) (node (lf 105015911211163) (lf 1026922976333267002) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348809) (lf 1130534358689366042) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583256) (lf 7453277321781414592534) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966579351) (lf 837755296893321244) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 1026940568519524416) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101304989) (lf 1130534362313244752) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 7453277327278972731424) (lf 3195163) (lf 3195163))) (node (node (lf 162734700544036) (lf 8412535047308448284716) (lf 162734700544036) (lf 162734700544036)) (node (lf 8560262142083443769540) (lf 9150566957436944203852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 125909316706469) (lf 8191102043237306908684) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 972878685722574886) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 7305766428382346068006) (lf 548869)) (node (lf 58827831861283) (lf 7379535393577343860780) (lf 58827831861283) (lf 58827831861283)) (node (lf 99739700883462732043010058) (lf 1026932872340865100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044961022799544484) (lf 7305676342096147333132) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7969930293024530235454) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 7527109351664846848054) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396644407632502292496) (lf 9150612004428334268512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7315693645) (lf 101166881308692) (lf 7315693645) (lf 7315693645))) (node (node (lf 153937533730836) (lf 954873077803057163) (lf 153937533730836) (lf 153937533730836)) (node (lf 1126002723126591642) (lf 109963645616186) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901719) (lf 1130507970812559392) (lf 8120901719) (lf 8120901719)) (node (lf 141303956185273) (lf 8781442895090918227990) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6509830173) (lf 8264979100320919928860) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182403) (lf 1035951066443415616) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690034775) (lf 1130534363923857512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 855785095008075808) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3440987) (lf 8560262121186212380714) (lf 1597587)) (node (lf 24741897609229) (lf 1035922479140831276) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 8486484175180238897236) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777095) (lf 8560145011103226118156) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927837191354318986) (lf 837755296490422283) (lf 8781560015069509140550) (lf 927837191354318986)) (node (lf 12550824099) (lf 1026920777310011446) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 138000521404464) (lf 5839167571) (lf 5839167571)) (node (lf 131407076245678) (lf 999903577189629972) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6862900449933387776138) (lf 125351037157387) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 8265123232001670463546) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136354476007636) (lf 1130514568285077542) (lf 136354476007636) (lf 136354476007636)) (node (lf 2056429) (lf 7674755344256643710998) (lf 2056429) (lf 2056429))) (node (node (lf 2885984291) (lf 8412616103305648078876) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 9150503904843137646664) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018385) (lf 1044912086343385100) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 7969885240535582031904) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3391845) (lf 8191246178216592326704) (lf 188423)) (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 1026940568519524438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870067985174806694) (lf 8781650055176219508748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 837769595577647158) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 1008906378532274230) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995510293) (lf 1130534357749841932) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 1071975465952673812) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397517) (lf 15301640203) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 109956934729792) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350171) (lf 1130512369932877872) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 8191075029336124031002) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 116558702215196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 9150566955237920948296) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345375905) (lf 6493947545257412608012) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359035) (lf 8781695102167609573408) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1400971) (lf 3342703) (lf 936857586492899398) (lf 1400971)) (node (lf 11879702699) (lf 981879283881033772) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 8412724223781565628506) (lf 14027448523) (lf 14027448523)) (node (lf 136355080093896) (lf 765699900402040852) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5704425477) (lf 12483387450) (lf 5704425477) (lf 5704425477)) (node (lf 33539064422427) (lf 9150611981338590085174) (lf 33539064422427) (lf 33539064422427)) (node (lf 65427317907527) (lf 1130491477735243802) (lf 65427317907527) (lf 65427317907527)) (node (lf 974935) (lf 7010501420816051503126) (lf 974935) (lf 974935))) (node (node (lf 4228112407) (lf 774704904928591900) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1035944469373550656) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 1130514570432561222) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 6494001599448057430048) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298467) (lf 9150593952646429409308) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 9150539935839179931724) (lf 15638012103) (lf 15638012103)) (node (lf 15504007363) (lf 7674566187574735667212) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 7969885242734605287460) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3342675) (lf 8560145025396877279270) (lf 286739)) (node (lf 90068884532267569981440010) (lf 8043618180232095678508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 13691076684) (lf 113813212455107) (lf 113813212455107)) (node (lf 61029942616135) (lf 8191120057635816423436) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647215) (lf 3441021) (lf 8560262132181328658494) (lf 647215)) (node (lf 11879694480) (lf 8264979114614571089974) (lf 11879694480) (lf 11879694480)) (node (lf 123709085573325) (lf 136354475212896) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676909) (lf 909823886718533652) (lf 15906676909) (lf 15906676909))) (node (node (lf 85231410240267290920763402) (lf 13422362635) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575917) (lf 112162668904506) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865737) (lf 1130525562998865952) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315186360) (lf 7231979443291280621590) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6510092321) (lf 900805692213428252) (lf 6510092321) (lf 6510092321)) (node (lf 125908377215173) (lf 1117018059967332416) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 738667307118788620) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 7231979448788838760480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 1044936280431722544) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 7822320301741961707564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458639373) (lf 8486511196778003169364) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407143526599) (lf 7969885229540465754124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 981870486713761803) (lf 8560262136579375169606) (lf 5435957261)) (node (lf 1507506) (lf 1116992771199598646) (lf 1507506) (lf 1507506)) (node (lf 14698586323) (lf 76973665845260) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 909835981346619412) (lf 958515) (lf 958515))) (node (node (lf 8043618172539877081226) (lf 1008926172627337306) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015575691422) (lf 8412724206189379584058) (lf 105015575691422) (lf 105015575691422)) (node (lf 52233044189259) (lf 1130500274902138922) (lf 52233044189259) (lf 52233044189259)) (node (lf 1941725) (lf 8191291199919214952470) (lf 1941725) (lf 1941725))) (node (node (lf 6644097059) (lf 918820091662532636) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 8486457146985404858440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 6493929530858903093260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 7969903254934091546656) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13422952580) (lf 3539301) (lf 8560262124484747264048) (lf 13422952580)) (node (lf 1062946280693858444) (lf 8412670155297269645356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 1117012562409111638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047274597) (lf 792716001010696212) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812111379) (lf 981884780365135883) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 1116992771199778870) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 138000520839188) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 6493947550754970746902) (lf 1859763) (lf 1859763))) (node (node (lf 120957017759898) (lf 16643981323) (lf 120957017759898) (lf 120957017759898)) (node (lf 6644359235) (lf 13422362688) (lf 6644359235) (lf 6644359235)) (node (lf 120410684874907) (lf 1130522265537675312) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 85769021210652) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 125357748158536) (lf 57730333745223) (lf 57730333745223)) (node (lf 9445746397716005126304) (lf 7305604284502109274124) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244351) (lf 7969759141945038684196) (lf 3244351) (lf 3244351)))) (node (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 999917876880851032) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1008900881645305900) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 59930564976683) (lf 891800691847462932) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 84023517546408279781031942) (lf 5771886603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038939215151126) (lf 1130500273828397082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7674593214670058078230) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829783) (lf 819740898383806492) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 119852807929920) (lf 55531042054213) (lf 55531042054213)) (node (lf 105180088500219139439820828) (lf 1130517869235929162) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326223) (lf 8191102054232423186464) (lf 3326223) (lf 3326223))) (node (node (lf 126456052375714) (lf 10469851164) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906181) (lf 112157300277324) (lf 128107668906181) (lf 128107668906181)) (node (lf 57731139018789) (lf 7010501415318493364236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 828759099599880230) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 8560226090190170095654) (lf 1138821)) (node (lf 783720904639398026) (lf 9150422824656682041388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 1008922871206690900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808136231) (lf 7453277316283856453644) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3359103) (lf 7674737355146901635140) (lf 1433745)) (node (lf 3959840787) (lf 102266795671606) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 136354743648356) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449960551) (lf 1071953475719790612) (lf 7449960551) (lf 7449960551))) (node (node (lf 87421711769747) (lf 1008918473160097803) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244535) (lf 8412670162993851039802) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288969) (lf 1130507971080994852) (lf 6510288969) (lf 6510288969)) (node (lf 2056411) (lf 7969849206241004863510) (lf 2056411) (lf 2056411))) (node (node (lf 88521290514576) (lf 981870486714056732) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111747289221) (lf 136347495776320) (lf 117111747289221) (lf 117111747289221)) (node (lf 123160269373646) (lf 101164465160204) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211559) (lf 8191210140623480274976) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 7453340386469849055280) (lf 4630683653)) (node (lf 97318390292621) (lf 109962706092076) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 1026937270387376212) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726941351) (lf 7674755338759085572108) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187981) (lf 837764092583575559) (lf 8560262142076933308496) (lf 1187981)) (node (lf 34638307581975) (lf 8412634131997808754742) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 1130493675819008012) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 936859778536783892) (lf 811091) (lf 811091))) (node (node (lf 51129505521691) (lf 14630469643) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356162593) (lf 9150611983537613340730) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909840411) (lf 1130514568553513002) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986733119) (lf 8781623039076013375510) (lf 7986733119) (lf 7986733119))) (node (node (lf 11476967587) (lf 918820093004709916) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 1008916274136924232) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025212065) (lf 7453160222693544607756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 8191291205416773091360) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13422952580) (lf 3359083) (lf 882809992917844030) (lf 13422952580)) (node (lf 4228259887) (lf 981879282807259180) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1117015860944044118) (lf 6376005711) (lf 6376005711)) (node (lf 8121032777) (lf 1044917583901540372) (lf 8121032777) (lf 8121032777))) (node (node (lf 10403111059) (lf 918836587893719098) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960776315090) (lf 1130494776001740822) (lf 120960776315090) (lf 120960776315090)) (node (lf 958565) (lf 7010483406417541988374) (lf 958565) (lf 958565))) (node (node (lf 1302559) (lf 7379472334386467536924) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1008918473160097856) (lf 13624713411) (lf 13624713411)) (node (lf 9224362949183415074970) (lf 104465953628222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 882806692369694746) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 8412697168098940895260) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1117002666804592712) (lf 57730333810761) (lf 57730333810761)) (node (lf 6913040483) (lf 8191048000041778364428) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 855785095276511268) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 8560172060188781084734) (lf 95118293082253)) (node (lf 16040452263) (lf 125355869110316) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 9150612001129799385178) (lf 16040714439) (lf 16040714439)) (node (lf 13355938164705535475786) (lf 1044923081459761172) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 12215107735) (lf 125351036977163) (lf 12215107735) (lf 12215107735)) (node (lf 11584825526706189451290) (lf 102260353269818) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48934106603593) (lf 1130517866014703642) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 7010555464011580047382) (lf 2039929) (lf 2039929))) (node (node (lf 12819095707) (lf 8412535038512355262492) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 704576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853149) (lf 1130522267685158992) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 7010555469509138186272) (lf 3424537) (lf 3424537))) (node (node (lf 7046750245) (lf 7527091331768779194412) (lf 7046750245) (lf 7046750245)) (node (lf 14564335817) (lf 8412697194487219961932) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 7010510422517748121612) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 7010555475006696325162) (lf 1204363)) (node (lf 1417261) (lf 94563771875372) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 14227783764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108203214755541699262988326) (lf 7305766414088694906892) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695883) (lf 3473791) (lf 8560226106682844512324) (lf 1695883)) (node (lf 1466515) (lf 954863182198341686) (lf 1466515) (lf 1466515)) (node (lf 1008921229322190992) (lf 137998105485324) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13503516619794991923246) (lf 891817184522125332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120407060603027) (lf 1117004867103031372) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 9150539925943575281722) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930389) (lf 1130496976098770982) (lf 136904298930389) (lf 136904298930389)) (node (lf 892989) (lf 7453367393773962166294) (lf 892989) (lf 892989))) (node (node (lf 123156108132496) (lf 85769021030428) (lf 123156108132496) (lf 123156108132496)) (node (lf 7822338331541218279556) (lf 8265060189303468556360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123160269275294) (lf 909804095509004300) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375401) (lf 7969876233336327274528) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1613957) (lf 3490145) (lf 8560145030894435418160) (lf 1613957)) (node (lf 130303739125901) (lf 8265060173910305767468) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 14227947604) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394278) (lf 8781559983183671934988) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1319057) (lf 981879282806915083) (lf 8560289168072744091736) (lf 1319057)) (node (lf 11437512780695877238806) (lf 8412670160794827784246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51132995625029) (lf 1130500272888872972) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 1044949469739221012) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521677) (lf 15033171979) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187619047604256) (lf 1116994970223198266) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12765570287955624935450) (lf 1130534359763107882) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640521278) (lf 7231844337501482516506) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 126457663258823) (lf 1117002666804428872) (lf 126457663258823) (lf 126457663258823)) (node (lf 141302345490593) (lf 8781325796003048243212) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408183) (lf 8560262115688654241824) (lf 3408183) (lf 3408183)))) (node (node (node (lf 352267) (lf 3506539) (lf 999903583229689918) (lf 352267)) (node (lf 7449468971) (lf 11543429164) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 15435874390) (lf 7449731147) (lf 7449731147)) (node (lf 136904835915977) (lf 891797393312530452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 1008908577555300359) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 9150593966940080570422) (lf 16644513974) (lf 16644513974)) (node (lf 52232775721031) (lf 1130512368188047382) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 7969714098252183502870) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612447) (lf 8043555121041219354652) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 116554004594752) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 1130525565012131902) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 6125057710773940551712) (lf 3260685) (lf 3260685))) (node (node (lf 3691307043) (lf 8412724189696705167388) (lf 3691307043) (lf 3691307043)) (node (lf 119311039013063) (lf 8265096220299510841420) (lf 119311039013063) (lf 119311039013063)) (node (lf 7181492323) (lf 7010483400919983849484) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 7969849213937586257956) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 8560181067388035842110) (lf 112710479093893)) (node (lf 4362477615) (lf 1116987273641803820) (lf 4362477615) (lf 4362477615)) (node (lf 44535523156041) (lf 1117012562409242714) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 101166210138132) (lf 1941613) (lf 1941613))) (node (node (lf 5972959255) (lf 1138752) (lf 5972959255) (lf 5972959255)) (node (lf 102816351084699) (lf 1035930175722225722) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 1130493677161185312) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988130267224) (lf 7674638250666331865110) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966841503) (lf 7527109337371195686940) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 119853881704512) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832804045) (lf 999917872384557144) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 7674638256163890004000) (lf 3244315) (lf 3244315))) (node (node (lf 162734700625956) (lf 819749697295401004) (lf 162734700625956) (lf 162734700625956)) (node (lf 1663051) (lf 8412724216084984234060) (lf 1663051) (lf 1663051)) (node (lf 128108474179749) (lf 8560036924712169029644) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 999900283486847014) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p34577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc67a522b807a4882914c46d014d489e1648330a44b05dc1965223816e47e2665c2790d4933266658cc9196204cc6594cc9827604d46644ccb9996339c09c8cb4a443013490fc0990d4946e60bd91b8a43b02fc0cb4d138122473c3d34cb79a2632dc65d5143807a450a90dc60d23b1486638b8d37228234d290bc1ab0c2e07923ccc8750f31344e11482251a2533fe0fa8cfea42b05ec16480f6a42702dc02647b9808e02443dc80eea42302d4048520f91321f1a906c0c70b86067a905c60f193132de1108cb6a413349c30b8d668eb7221c3ad50ef8d7a1c8c877886aa40f1cfc902c72321de225a3abc8450eae225c39f52039ad247f46bc52018be6471e35e91c7108947fe44387a6a3fb11d48f351fb82b204d404880710eb31d944428758a3f3018c01d8084a3ef013c8fac72923e700ec0a951c388ce470a8f8c7f70e9f02443a7876ea3df1da404851ed81220ebc3b491eb90ea1fc23cec79d106a1fd2692c049009634928e1c0630e2e470a8f4c34b09d20eca8f3c7170b41479638b845f08c6352c8a08d46a36301948d851e3a28235aa88ac03d2229478605a84590e953336026803d1999477e03491dd88ce029a3b8c8750ee147665ca869717211ee63b888750ed11d2e048876d050a1d2c3dc51d780ba017c67651cd84ea0b1c0f5478190c61e024afc95f23ae46f28e5c147237d257e4af91d9239a34448e5817b19ca03ec66851cb92be472c8ec51db910e1df28ecc7270e32092c127806704e2474a8ebc719234702548d151d5849e474e0db821ca3a311c42d047ed910a1fb28e7c8870ecd47360b891cb8e324716135832ca35f02448d78792a37f1c6438b812b80ca04aa68ec17106591e6e0bb919c8ee71dcc431879a92bf46fc4af91c51a7e1ca438c832d012a026c0bb8171050e355411082251a3a331c020814f010946fe4af91c51a7e025c1358d550442089468e8cc7008201324afc95f0e32472c196495fa37e257a8e5c09704ea09ac6968d5503ea34748e4c03d0099257e38b817f02f605dc0b88d8519ca257c6ba91411ada13a452b51c7913221aa8e2c719236f019c8db51c3886a106a894c069225147063a5879ca37f1ca439287170136028c0bf817702e2361467e8d110b1a162429b91ad1aea106c4ae8a5902a210d42e751bd807601328ddc89b10b3223442c51b9859203c28d8c7190e2e46c28dbc271043146d61f88052a36701948d8c0d7025d46be442876492bf33f468891ad0e521c5c29b814f12bd46b60998cd0a35735b48a08d74a353025404b8330a34f09d48d2c1b503d5468e04b832ca3431c9c363803d007e18228cfc03f07d9467638c87172337019409750df88ea1682195c6dd21bd0ca619580a106514666051832c8f8b0e242bf84d48eab1d543e241c1837e0704369519781da078c77851958a42464e32f870c8dfb132c40c86fd0ea71d4c44051918ace061c2d8407980f2113a8c7c877231b1d5c44b918b8dba1cfa8b1d1630f8d1d4643d87510fb60cea8c4c299055d461e379918585ba1c428c1c18f0a0216c28c0c7570fad45fe3eb917d8eae225c8bc517b836e01040ed51798dd21cfa8bbc33d057a45d63eb87bd91321ef28b9c0a50b3d45c62d7916f9026223441d516d8daa1bf28b5c5750e6145a607682bc90df21bc35e478b8f16205643e8814a2cf03743694107820e1de63a98778a2cb2044411c8991045458e44c8876a2c31d443e082bca2bf204440dc8991035457638c8303060a0a9c10b515b8b0601e40ca8150a2b31bbc280915781da13ba8aac26f042d454e28f87430e1945462d784a390f621f441e449b89360264251514f8c061cbc26a514d8dd20c6c15d514b8db213dc25384c8a29306e40db8306a28f0c0c1838067036e09c410b5145818201328a1c3fb00a544161ae9104a28301a4237835d083d44fe3a18668860f1c64183513d812a02642ce513b817e013a89cc7f3226f218c3b9513585360ab2899c09f005544c636b85f9225f1c8c424887d111d44b60dc81bb0da544ae23783b8a25311c420f51278e1a1bc41e05125818e0fdc0275123817e05bc0cb512188f2029a88fc57b089544760b985988e271bc4389511b817e05bc0cc5119817e013288bc0bf07e2013a0d0c57b089d066e0d08095033544561fc8050a227148c38a51118d221cc2887c0c100a144361f98050a2170314147510989061fb4883c88510094416034846f082d440e39287290ba5166e23584a1012a16722cbc59b0146165a880c1730b7a11ac2ce50ff88d20f841dd43ed81860fb402750fd88d20f841dc50fb8e460cec445888d0fb143e60ec81d1005543de37185190df943d62c18730a1e7157c200868321e314ec391882321df226444450ed837a0852875c6d50df617cc874c879108f223442350e78e461ecc4348890a1cb1a442bd8730a1c7157c20085408933156c29e44918922126405350e18daa1b7432186470c921a5486fc6fb21bb1cf486dc87721b3226444b50d78daa1b8428386fca1ab037c09450d38d9a1b0c321863d04ee07aa868d0d1186613e462a50d189fe142c60f50cf8daa1b8c37e50cda19a0c24188898aa19b26841868b02a1972dac1878a54a1930c441898a28a18f26841878968a18b12c4259802a85e30a5418b830905e1430e2ad8587095614ea37cc6d50df1) (ReplayFast.packedGroup 6 0x4bfc1d783c3009e4c4e00c80f286a74c348eb835325ed34ce01d910e86a7340c69b8d3f08be347c02492fd1a6602440598d3908d60d4c69e4d339a7e117c68f804901821da443a87f106a634f4977846b06964bfc69c83af07860f146998057807e015a986d27f1a6e4bec69c84531a3e012497e91d708f211dc9868091262302bc65d930f8076484a986cd371a6a0d2c6768d3d0a6e114c8eb8767110e1ff42038423084e34cc65d803f24254bf697e825d04b6348a97ed2fd1a614c2e04c930984da0a3a983c3c300a94c16228845b0cda3562980c47325b14a3e9808ce48a6b352c69786731aa914be29a852f21dd1cce94787331a5d4c0e02f87b888171ce420553018ce63362963c0910eca221496352ff9a7e185c68f44e789ce13948774cb38e521c5c393806500c601a4659844b122a33d297ec2611a3d4a9615b92a4a5f711b493f416b82ce05ac67191b119f131e6691895f0e2e1b1c35f86471ab2185c63c5289a3b61fba551d2891545102e38b840aa3cb47946aa52f78e2e168495952aba556355297ac71718fa1a5c63d50f1a1e24bd497b92f90e724a8a97ccd5d08d2356297bd2f51afa11a46b652f588da11dc6b452f388f211b46bc52a38e2e1c646b58d3d1b0a450417692a31ae524562138914840b161410292aca5e30d2c9584b218e2e1c64593858b16414bbe69e84751a690c7e0b181651abd081623e87290e4a06042d585cf0e2e1c645938c6b040a0c7c69852ed8b5631b2195c6d506554a7e2b690ee926b1c5c033929f126933464af8d230e2e1b1c35f83a90c8e3342975c0c925c9334630b8c7a819f033c66852e98fde4b9e44387fca5cb019c13380a6883701a420d42378fde1fc444388750ffa1da42038091084e096c66082371a614b8e04c819ea59f185c96752e185a60cc2969c717083f01a420f52cf8e322cea946c673152943c623584751ad1328e13480a6993f35bc6be8673193d06c63be87a70ffa06c264fc3a90d8e1afc38c92cf1a5119b613b928c836706cc2d0420d82c6017496941b388ea11e46b640118f4e1df402e801100260d34087820f04121584189866d21e106c6176825d02c6017438c85390a6610143398409041e238c10684210d16003c0d381b30362087c39a810f02620c4c03690ef193e328c020808aa5bf11e496c52dd91361cea96dc0a50b414b6613b86a4a5af095c1308d20a5ab11e493f52d381a60adc3dc52d19a56361436386bf0e3235ac967c647259b185c59c423784ce08da965c67121dd358e04c828e92bf257c6b152c98e7235d2963c80509094b1611291e2a58711cc35252c18e32019c139821d00521c5c239841ea57f11b495ec2730d494ae695c8d74a57746b468852b3a56634c23b7c76f01214ae639c8d72a56f338c29b8ce0a357361429b871723554ad638b8d591abe450429b8d5aa5674a9c69f522da45a33f2958c67308194abe17582e521dd4ab62d59106880b0974176801100260454202820ea5571ce46a952a9870a1822953c7391a794a9627487b8a4771d9404851e3866e0bb45024733a51e095c698440ba3c635ca1a9c7391a610d4602e846502ae1c5c38c83530e72348c91d8ca91ab614dc3398b2b0416102c20682e705de1ccc1a843538e2e1c641a98d06a54719cc59543539a160bb4339853716550d46345801106a20d4c877813702214a1e9438090a543087c10c529f8ce634c294ec88d10da1af294dc31b15154a2618d928895471c5c38c8aa3063a2be294cc2ed06414a5e051929581421a9291dc0a101361c640d181ab24754a4e2d18596a523183435452198e521c9402f805b00c2340c65d8d372432470c27485cf1a7216ac492528f84ba094c6a1528d8c721aa2945c5ab09114a2638b871906322a32943c76b10c61f42942c09501420a3a941c45d0121336e6a182b719b546068c08b00a39f005404891cf0e8d1db63b682090f5720d43d551d380ce474a940c17d01e51fa643a87e88fef1f543fb423780c61c6411b8218a4ff09b435247598eb2024293ec88724f71d9c0485107812212248838764a4f334bc1768d42a4af019c92b5277a4be0d028e6c1b5239949d61768208a4e7156c25585870a7947160bb91c4a4e3017c104526f8f4a21fa925d24b012149b6062925ca48f1b54923526b861e0a041a0526985022e52933c30906320cea932c7270e32093c12682670439495e38c9256a4c7226c3e4c88d0f91498640687d50ec51d863d588350ec14976134828ea4b34974674871924b200f4909804d2232332404b8095133e2624196831919e1497e43d87da8e9f1d3c406525d8d96496e0e482b0a4b31ca40a991f52425495e0de826f0439495637d92538e4621e4446888a8f4b21a43d252518d96493e026803d0561493600c803b02aa04b28d7d1af0321492e431876a8dfb1b5425485130aba1bf23a9c7531031492613491a48947128c2d84d1783ea345a923c6dd0df5491636582b0a487226c412c88d104921ee43e887aa4831db4048523f904221044504813911a204a91dc21d1a61460638c9181247548f638c8b0123030c7418c8aaa8f8f0cec8c087c6a4770c6c54a52398dce162c39f52379ab6117c6b1523580ca1c6410d8219004a02848ce51cb82da472a919c64b21d546c60ba91b0a4630a5418e82f2a45f11b4352522d99da)) (q (ReplayFast.packedGroup 6 0x34346bc80b1250524562298091016a02cc68248d7816e1ca40a791f891a71c9439485cf0e2e34bc6818d3d1a720cdc29b85ab16f5102e00887290e2e1c9c225815111961c9c12587290e2e1c9438c85cf11a60bb42058537130a2c245938af9141e01b40c48cb491a71c9439485cf1a5e32ec6818d3d1a72109c19b85ab16ad232e23c85a08023232c00848d19aba356c39487271982112c0a88427026a26da465c09524a1231e01e914488f700ec8a241138a6e1ce4089440b8e3233146878d79026a109c4bf41b385da4a32008c7190022019c13381b304390c7e17582e50e6a43ba174c0c9046f11ac05341b3818205ae00d804c821b1d6403940118d8e1afc38c801102d6033c0b1831f1ab6348c698895f23fa19cc3238d5918f2185c0868b3882d706cc67892d502d506ce96a831e8023475c38b8011046e033c174840b0366356c4af80c10ce6231c23d85a107521c5c95a8cd107c2014401d91f51992276223dc47508f5231e060852f9956065a0d9c717036635d439c90df1ae506ce17683a90d961afc16d87170e3206cc463852f16564a3c33982b71a5914be1d481b30e2e168429748c78d961afc16d8475154614be29b92b7056e34aa0d9c2ed0e2e1c645468a950a6e19cc0d98d8488170ba411b80cf0d7e1b1c38c86470816356c6918d5912be030430b867313d631e2205c6bf046e1b1c32382e9019e1b2c00882db0e320bb42058d2719c235d490482b71525102e1748237019e1b2c35f801105b6102c8f3846b0a5d1cde4b6831b12f914be17687170e321cdc2978a8c8e6f1afc36386470e321cdc696867323011cde38c82b719be339494792cc8a5f026435f86c70c8e1ca43938719152a2a4c33984011a5a35b45438613089611146c3803b2219102e17686cb0d7e0b6c5518537263a3612174c237019e1b2c35f801105b61c5c6988d371a3e336469f82b705d2437c953435380760142174cd3f194a1c5c36386bf0e3234d432392ff15262b5457482e385d60b9429c85330e6a19c433590ee846f1b2c35f801105b61ca4393826d25f608dc92c8cf119ea33ac6768cd319ee030415b82e308ee029c031840b19650b8e6758cd3056e496433a866f19421c5c38c92d519e633e42748a8b158a1cdc17182e90a5d08de0088353046e0ea423b91fd25f609b436586bf05b61ca438b87270182029c031844b118e356c95a8d5d122a3302463c7170e320bb446388dd11c6235c95b8401056e349a11bd2fb04da1b2c35f82db25fa475c38b8d2524fe4b5422888cb1ab6348c6ac8d5f19ba35741a584e90a6e2b140f183b3046e442c97748cba5aa49fc97d871905da232c55192b711a2349c6b38d73056e13a454548d18e521c9c38c92b70a6e34ac6b582b7152a2a2c20084e3150e360422584450076445a465c4511a4a1ca439285cf11a24adc46580d31a4e359c6b992f72549234638b8719151a2c8469582b719c5232e22887190a6e4adc6958d0f25e6034c15b80b3151e02443b388870efa061c0874353a5f609b436586bf05b61ca438b87271a6234dc68f8cd901820adc1a98477014e018c46988d10817112c20088ca86a7336438b92d51a6a34f427485371589004698a83532616033c0088b2923fa0ea406092fd0e2e102c6ad8d07256a257c3398cd107c247dc69989d9026a3302668cd5f1a0e1ca438b87250b9e35742d58c6a881747f41d480cf23ae334420582ed23fa0ea438b871908be19cc4708b2b0a6e06c468788870ece024405580b3198a480c1f08d3299a30bb48fe83a901821c5c38c8d112356044c1f091f71a66261409a8cc682273614394872502252ca6594931722452ca635f86c70c8e030438c8b291ab6348c6ac895f19a2185c33989eb9672042c4f58caba3ea0132594c6bf0d8e191c1768b291a4e359c9678d7496531c5c2d082ed165219cc39c92d096531afc363864701821ca43928d6d1b0a14dc98c91a10227173c98d8d7c819f48b492c4011a62a0d4c985845101324bf48eb87170d8e1afc38c847b0b0a47f42358d250c8e033c6ad8cab1a4e359c97b8d7505da185c0488b290ece1da4443887500221fc498383ae819f1afc98586c723ae0d4c23d91fd0c8e3494235858508a2026497e8719019e348c6ac92ef12be0d2c30b80910ce61da463c8b3910ea042c3f889eb075e0f0c8fb40cf9a4a114438b871905da43c40678b2b0ce6344405980910ece221c3be92bb022543c664f9202819f0bb435f86c70c8e34942288719019e19cc0d88b39110e1d9c04880b31a02185c68440cf88a2344405980910ece221c3be91ad019e043a23dc47b075211a495c87250e52173c22892fd21e2357c6958d851a1e35e49518049016649f40d850f18e2e14dc878931b1a0e257c2d5867318d54c6e38b871905da1ce459385ab1a2111ee04c86c70d7e191c23d847d23424c6c95cd2b91ab54c6e98d8d5f1b0a0bb498ec67325a14c6e35f86c70c8e14dc878931918f219cc4af53198e2e1c641768739165234b43098d86a3430fe433291a100a103c698880f0a62f47d488c531581e64c4600c9118a61b0314984530ba61649fa97bcd6f0166342a977cd5d0166341a1a9d1d7261a0d4c97b8d371a7e117c68f804925fa1c5c9778091256644049888d38a5df34fc22f8d1f00920304698876910ea1fc439c92ef0696) (q (ReplayFast.packedGroup 6 0xd4497c80a68817357c68387290e2e1c946ae85cf25d9082669183390411100e13986a887db00f4028433988f24a548f342099abe14dc10492bf1a62030c6a187170e4e1c645968c7d040629a412481f9222a3582104cd0702b201746a180b1009209546af845d01221dac43188330eca221441785370d2a1c9465487290e2e1c646ae85cf19a216ac4978b7b164e164419c86e70e7a225c44d8899111a222443683ed1a6209cc10e88cb04110fb6337867505de1c8c35e8137084a129c2b7420d8e3206c6581831d1559013e0d8804f02e602fc29741b388ea191a027c1b10022013c6938d4b11ae22da027c1b1009e019c38c80bf11ae013400d803b24ca086a027c1b115aa00440d8804f08160fb4959404f9a5e013c54a41b18816004496b816300ba1b2c35f87190362026c05081b31a4e352c6ba8d0b00920cdc05892c91ae605f416d8ce1247a0adc54182ed0d3234dc950874a836706c4050809b0022102c38c873502fa06cc10c8209047608346808cff1a09083610f86cb0d7e0b6c55192d702c601741068337016248f4201853319ae011c3a5453380921d2a106c6cb0d7e0b6c38c8d21194e355466d820d063f0c6454b420d954614cc29c8719063e48f20d9c6cb0d7e0b6c96b87190a6a08346808d031a22335415b81b2841b2a8c299853902c6017438c8337016248f4201928f008e02443b588630fa2245433986710cd6329468f82b7041a2a0c37392ae922b058c6968d3f056e4a6229ac7190a6a49e48c047358022102c39a92aa88ff1c5c38c8af9160214dc3398d848363004420592d702c6017438b81b11a4e352c6ba8d0b00920cdc23f92c91ae624546a58d0b016201743948717198605441048135014a267c2ce86990b4646ba23fcd4b1a160cdc38c8d3705d70bb458141b18022102c0d8847f05d61cd218fc6710cd60c7c54149158b4201240338719014a11ac10c821f047647840fa8d1a91c3168c05b803b032204c465a80868e6b102c987872902a21cd468887391a1d1cd638b8719066e1cd439c8cad198a237609a899712fa0b8c4cf47358e2e36146638537026a265a23fcd550e72354c175d30f0e2e4b6c104c0670e4e1c648ea82188363004420592d702c6017436386bf04f6237459c820900c602dc053845108d611d4692864705d60bb439a8b290ece221c3be87a708fe003c0d58115036234b223fc719041e19cc688833716050bae69f8d03066e4762104c0110816237439487270e32092c0a882eb08fe2ce400892d70e2e0824235859d0b4632ca104c01108162374394815105d60bb4393824b18f22ce438b85a10356012417692d702c6017422884750412221c3b389150e6b327c6b4420985da01743d381b10412089466342eb8e4e092c96b87170e3234fc6528d1f1a0632ec0248337026a32ac4cb895512fa267c2ad85390d0a0c2c17587352595237696b87170e3214d46908d2f24f247946aa88e116562c0439c831b0362354c443879723fa485c6a3440b8e4e0044205806704e61c6410c821d036e093c465c01b242522de0fa8d188edb1ca438b87250e3234146a980b70a6e029c23685cf1a9a16ac5bd8319164d102e94b840a88ff34049628cb88817004496b816300ba102c6938d37009206ac176876d15aa34dc6a587290e2e1c9c38c824b198608940568a0f04121e9c44387670122163c6b991011ade112c22a8a091ace11fc2168a0707ba35923b6cd3705da352c38b8d0b066e232c38b871915f235cc2c68af68817004438b840b19824404666804f15aa0fb6176801125ae058c02e87170e4e1c641258a8d044a02b450788b7142614dc2018d2b012206ac3b6404f85da031c38b91010e4e1c643648d530a6e237446b82491a2a283c1138cbf0076022402783ed224a1f146678d451a9e13145894ccd8e2e440496b81631a5e347c69e804908ba14dc56a8717220234f4063805d197602b4048876b10c620cc98b81990b46170c2c88d3b09c2137c66c8d3501e6009c87e4cc1881611b438b85a1167132d62498050996701240b1805d0e521c9c38c824b02a232ac17681ab196631e46608cb5044a02b450982090806344a660c2ed18f21ca43938719066e478c5808cb7080200f457983ed089932ce176804900ba1c5c38c8d05197e030c055813512a626244c282270802100c8fd802f199932ae0b1805d0e2e34bc65d8d03026a02b419b8191133e265c3ca8403249532863b58090967300449878b218e521c9c38c824b02a22c841768b3918f214dc68792c5198931e638b871915f2283c19b822519692ce638b87191a0a32fc6a981350a6e2612590c7171a5e32ec6818d3d026a0cdc29b8996881700442058d1f05da2c8456a8d211a3e34a439487270e32092c2258cb9084e08945044b218816347c17680111a421c5c38c8d01066e2be429b88cb1a55102e008840b16422a52594c45324212c8623c91e695d30f0c0274a95952a2b5601d9118952b1ca438b87270e32092c2258a9505da2a3456a8d4d1af2089429b8a0e951b1c9c12587170e3232fc6628537151a283a56ac7170e32109c5048b09044a14dc6a94a958e4e092c38b8d2f197634f469c8537084e28f4546ccb711af00f488c440b80224b5c38b840b119601240b1805d11a60bb40d589eb0ece221c3d38209043e235a4f5c9151a9a) (ReplayFast.packedGroup 6 0xefa44cc4750771225e2168070912b0fcc029489388d20ee2448c70b0cd109161228730911f00a41d0488da25a076a445c4e901dd22261aa83c0910f0a6c183488585c20c9a43ec61310eb0d141d748738fc21c8a438c279065921be89785f690db05ec07b486b88aa043235ec7550d7910fe05e843f011121a62be815290cf1c8c432c7e106790d6e1ad83590da5218e0b287e290bb09e419748578eda203c2d748558e16199a3cec79d075d043602d810c90a702ac8fd485180be49d2425c457251521262c2921890830184958483f80c24bc241bc04b242d20d622e91e890671c648a345f58dae17d22fbc6d70bed043e02e810e80e7016c039420b80be082a088c05d0221045602e8114875f012c1d7406f80b601ba204c06108110eb602583ac8767012c1d943b180960ec20f2c04903c903be02380ee880f0184203407180b601c203ac05b00e9133e36c84ce899b1b6426644cb8db2132a107c05f041d1036030840c8df71b5437d46ff8daa1bfa264c6d9099120be86490c68bf31b5c2fc45f18dae17c22f9c6d70be520ae43e886e904321f4428481f90fa207a3e0c87d0f811e8e43e87a28eef21f43bb481990fa21223b5c88d0ed51ebe44687ae8f1322343c4474790ea1d1a3f1c88524751f863f187e08f9b1f8c3e647b58fc61ed23c8c7e30f21203e420883e901b21044154803908220823ffc84110311fee42087fa8f1f21043c747fd90d221723fcc86910a51fc643488028fd721a43fc47e790d2212a3a4c8990e911f5644c8856895b1f5425647d38faa219a3e8c7d5106d1f3e3ea880c8f671f543f547a7906a21923cac83510a91e4e43188328efb218c3ca4735910e1cd23bdc8870fcd1c8e44a87228edb224c391476b91161c8a3b4c8890e451d9e44887228ecb223c39146bd90e61af23a6c8710d791d2643586bc8adf20bc2b744ad901e12b200ac74d00291d1e3a480148e6b1d1c00a473385da058c12e83208ceb05c490e46718de24652336c06722a9105e03484168117018c045408980c6022220cc06908311076034841c843b019c10e421580ce085210bc067042d086603382188cd7019c876421b80ce086a181c7190605154e38b85528aab1c5c2aa45578e2e155a2a8c7170aa1021e0318086810b018c04243058e320c12180c719060114e603290d482530194094412780ca049a096c065025914d61ae912a8a6700f4887452f81864452273c03f222d11fe13c9228884b21a43d940f182de03c2205c1730b7606621a8c5bb03350bae3b887ce85c7031c24e420d906a1f4a097c58b14ad02463ea87fe809f22143bd40118022019438b8719009e05b4988812e809f00440488729009a484c04a804e819f009c1d2409180ca1ca438b87192499013e0aa91be8023004492b8091019e013c13b922b19de09dc67486a303f618a467d409181221b2c104c8d7056108161f2863c8227135c1d240918022495c8eb8727009e044c6ad8d431a6202444af8673040a030c1048051007a00ec8fa8249196e33244b3420992be1b1c35f83f907c2358431e920b1ab108160898d5b0022495c69891d7009e02444af86731a0e4c3c468409184ee48bc9828d0702b2350c05892570e6608246ac804b01221dac43188330ece221c3fe834b1a6232a439287290e2e1c646ae92d908f2173c6af85370b5633442038b270b2219bc33a842505ce0bbc2734113809e004492b87190226352c6858d37066e0baa089c011009e081408982e305da0d441064353836a076a171c0c324ae1ccc6978d3f1a060cdc17183e106a6340c65287290e2e1c640a888dd19750b8e92b8d2f1a060cdc39c8d3d0162117c0b191d70e2e34d402580910eca22143c982e300c623842cb42e380961ce469e87290e2e05449498caa822700440279257040a0b8c17683510226013438b8405812a02642d042e38e2e1c646978d3f194a340c19b8b9517020b8c581411391a6044c1768d531a1e0cdc23f4205802209dc917820486a31ca438b87270e3200ec8fa803f199211344c28989080225fa106c0c300990816008820904ee013c0b192570e66475c96c809f0132028c23c8b2111a608343b6803b13d61d9c3b4888710ea1df43d387f1080a1a8c92b8209041a058c3068ae906a20ebc6b58d691a1214dc05a820486a3116c2298d6886730f348f6427b807e0132027c04f0021083639287290b9e1c640258d351ad635a468482ed0b56237a104c4770cd9013e46380c104d2495c393828b237a0932008c209009e00446758cef11ae07d46744209809e00446788cef19ce0cdc104833919fa33c436586c70d7e4764106864705b605f48fe42098022013c6788ceb19de339c19b8209018607d40fc8ce9222a33ea104ccf919ce33d492c87290e2e1c943938cf70b9e16ac5bd840116ae4c3c225404f8022013c1048d231a86235c68b4209809e00446ad805d1a0e0564104923704f6350c6838d2312be1c641a88067081608740db8d168817028405291e686a302c4024825501221d9c44387a71a6206ac3399269041509ee4af8d5b1abe14dc49a840b04f60d444af86c70d7e18fc97a435181861c9c38c83f9222a014400d803b049e086a13dcd5b1abe14dc20580c308fa257c49a8d0702b201746a180b11a46012412a923701221d9c44387fd0f4e1df4698827b25e2)))) (q (q (ReplayFast.packedGroup 6 0x3ca97bc345078e0eb296bc03b25ad46d601f91b4a5eb11dc1dd52e381464b8a970c27525c14bce04c80970d511d861ab84168a97152c8cd4005838207aa001c2ed044a00140878003001e1d82002c7830f021eac3af8851000a01ba978c53702291d861298760a5df058406980eea5db0d9436952db84b6079296cc16701dd4b5e05b80508f5b082c3d687d30d3d4b560c792d199f21bfa967c8150fb54b363fe8828a59703cc16d52c990f2211c2f852c58e321cc295fc6df0df14aee25883a0a57317642f852b78afa173a95ac17122294ace35b84c10bed35a62b18d68a5631cbc0a752938bc24a4a957c29f05614aae2ad85890a754a9e348808304954a961c083930055033e00c80cea5471a2418781cb050208ca950c31b23294a6634b861c9c97039472552958ad6039490552938cba180a947c6050d9e0ab2946c1cb0bf14a2e03480650aee15526dcd28b1b72108c6d9528b884e10ac7904d2986ce34a2941c02103d549fe88b85b0a4fb124c2e952798da20aba93ac7ff099149a62b4923ca4cb160c22552598ed621e437f520380c6019c3479202a4a7147426a52518e5e092a926c06300ca16040a9524b89f248f2503c093140d48f666e8764a47715c40cc5237844e0884709522d813e026c03480650b3e1552913c6d105613f4e6f782251fa5399e2ec85f29cb3019c72c9227026a04e473352279cb2018c0338d930266376a90ec765243321ec683521780c601940a95213880214ea908c4a909953cee03480650ae63cea725ce4b1b1204d472651698dde45a2905c4a709f6132a904c4010cf53cee25785568c4318843694e5980c6019c0328dc51e7604ec72c48c9863a0c64464520584960274049828ea40707541265201a40a1cf272dc6cf0561377e6ef8e5aa3f31b8c9004ddfa3f239ac09c8ddea2c3458444e4e5b9cb63cf2900c2bd22da1d5444151fd8942112a8fdc5890a79374e09d81331ba520ae415889c9a1334243b24d4f9a9e1322678c6d519e1396e72d813b1b9547e609981351b3147de09c8de8a3eb09bc0de81eca3db09a48f151e98d0a1a5c3b5889b23a9070e0e181c50da5479e412883b0b61479602f82532481478e0da81eca3c3031414351d98c2e0ec28ebc423085a38828eac6e50e7946fe06291bd82e2029a8d7c0c5235b05cc05351ab84ce08d40db8214a34343a437d5195861e0cf28c0c5d90bed455688a80a700ca0c1a8a7c4270846366a8a3c6d5225b433c18792528583490c29e42b985721ad4160512b8a6e101a3b0c2250ec136d630b8db48ec301bc3b09270a24b0584069810ea2471f844165117901e1db288ac06704e2029a887c0cd01a6362a886c0dd233543f6022802aa1e3179c877c6f50da543b604c80970d49435612981a70442082a864c4630c1e0eba863c0a5013207b400d80509f3705d406b80f8922b19e418a820106010a4619682fb1229090e12180bb01110a2614880970511163e2c786990e75361e18e90cf21b61cfa6c2c583010605526c0d0d90e7535f64c0831115e935e62eb85f29aeb129c27a84ca9ad3129c6b44d738bae48026b7c58b247235b62d88d6b901e22826b4c4f52472132c6b3c815113935963a185790e6135862bc84d49abf0c5491c4d5d871213726adc4d50d9a180a3e2c4af0f893566138832e9aab12bc26a4d358a3e351a1d3c3091a690e761ce801d074d354e36786089a9f1ffc3b64d4d8e861cc26a5c5890ab616c26a3c5731a8b12bc26b4ce78d02339a69fc121110d34ee40988470be21adc26445438b1a150a69cc4af09b534d618c82f49a6707541584d3185360ac2697c12102a534b62c584ff0b6134ae1c784dc9a5320542644d278ece1ff433d43598d9a1814301804506b20e7a692c5852315348e1ca86089a430c541814d1f8aee345268dc78f0ed93466409858b1a2f20ec2d74d158242154a689c38f229d34462f2802a9a1f162429f4d0d8ffe22048b64d0b904e342640a84ca9a0f1b748b64d0584e20cb2681c77b100d34062f285e30055338e2b38ce299ff142c264836702aa113c0c0847d0b6933ee257855099af157466b4cf9a4be0cf267bc1950326029a678d2530df133be14d830099d306dc10b4ce780c2017c66d4ce590f6216a671c05d00b60c440c4814299c349cc66fc82719bb21ec8b64cdb8bb219ea66bc4a90a8133562ba855699a70d541ed83b88e9b18743fc874c99a3106c20f83570341333e3ad87ee999b05cc06382369993011c2748835227203ba663c257066e0c82662c257066e49041068320998315f40aa4cbf9bca10b47cd4cb98076021a2e8c6910899172e2e8872d0b9532de0608cb5807e44322ffc5ff07420e941f7857309ad32ce0ed829d055d32b60578033085a01ca655c1270256037c2a84ca982e2067a653c3f700a918d6235859e8c5f18bc31a86d2994b14b42d04c9fa61e05321b0c36106be1b4a63cc26b16412ce641588270a752cae254853a96530a641564b2181920a3a57cc47507812a8e22b87e2952b02ec1474a8d82fa03e2541d1750675284e8dc8a0f80320132503c017009927ae0bd826b244d259e050819692bf09ac88549358afe1cc2497c2ed02c6043a48ac32d065e2386150830691bf09ac14748dd84d605fc17448d38b5a120a468c345075911fe0bd847e91970d6c1d148b788ea) (ReplayFast.packedGroup 6 0x1764340943fa25e17caa1ec36301be44cc20f543b8de2191aa1cc58d0a7550de373858d240d50d620f8467089d50ce0c3899aa863028c197542f804e107aa16c58b188d50ae0c29424a85315fc1cb84da98a714542818c52a84f0c5c9eb542586364f5a9bdc6e126f5508e133821ca8430094013821d014a107aa00c0a10146500268bc8251a2d507e24a80a6a4ef49dc8b64cdb8d02336aa0ec6e906361cf267fc58310f22204409880f19fd506e26694198ffe21329e0c47304e65002693cd270d561ab433d92cd0a81349e3b48d2710464f020e2c1c5036e1812a00c21d0052107a66fc6dd0a16337ca0053d1a7a22272a0bc50b0a1e2f22a0ac50f1795504e1c592928943031c250541182120c0aa07c65b0bc250329a8c65b26a15036378863ca8171a5c5e954098d2e3222a03c697187950162c4858b1829500e27f85151751500625492aaa7ff132427683c50b5d4ff62c69328a7f712a48b28cd6a7f3436491c5165a2ca13229fbc58925f54fd605a92c6a7e7208c41c53f181ca1bf29f7c0a1033d4fb68c7916ca7d7177c34b867ca7d3162c2d853e7836e18229f2d2391ad64cda9f1c6470c7e197c1dc53e18926148c2e453df8cbe18fa9eec38b0c114f6e022844ea7b30e3422753d799f2433a9eac39927a7075c30453d190f6491a9e7c16d014d4f363b58879248d4f2e284850b17ad4f26133828ea77f21e437c539b8dae4e6a0a0c18902814ee60de826f04394eae0c48b98977f142428584f5177d4e6e340939aa74339d475d85ab1d854e6e2ec8d26a6f713fc91e400384ae000a96ac51925a9361e3748d868bff01142ff52c988c24dea325c64b259101be058806ea46f02fc02a4fd3a46e3f4a664c16919914e2e34093a0a6a71b849cd523b82da48ea018c03126a54e0e134930aa5e3059497851d988c6476244bc0af112d46fe13591be8a8712ac2a14d0f8ab6343a428c25d10a1212e059884a9083117c420483f88b620fa41bc25f106d20d60258834a4a715e492953578aee4efa485c57312154d160df93aaa5f3114c9c552e182f24e0a938c17924e14b060179356a303160c9a2511382de03ca6bac681230133f60bd92e099eb035c97c4cf3863645e242ec17f10b933b62b18d74942703045094ceb8e86444a35fc05d0e2e018467a914119e6017c676925719d64b0467e86c70d7e4ee29e3c7170e3204b4013812b0146107c0bb8010a1ef1b5487b454b82f2152a335c26f0cd54f0e9dd93c301114f1620d8419095e0d5c26d4d158836106401483631a2a086a9e1c01b003a085c0528418a7831adc2a053bf824215529dec1210aa61b4418353bb812e026410b802908314ee630b864712914ede23a8cd28ea71d4c86b490b82424e42483c5230a3e242c1b88906a76b147c38853b38a3a12bc6b053b18f5e08ba9d7c64f03961a246bc53ad84d207c23d0c1fd1af2211c3d053ab858607ba9d4c1b503dd4e9e672916ca74b0a6c18153a388e6100a96dc1ab25b535f66be8309061a264a8fbc55d23ed4e861b89180a73f4e746498687181d4e76341868118114e6e27c84a709e147de2b58569136137566ea91f71e894e662bc84d6a72f1bd42f0863ca72b0304147454b81be152a65cc0b719714e4e0db81daa72312bc2a9538f8da60d6c9c6c5e9005506be36e81aea7170d1c2118406a5eb189c97a466d837a19b29c4c28904ce09329c3c0bf26214e1601c83d30bde0dda9c1c471268d46e606b91b8a477052491d81288d47190431e82d501f11a8635080a50d454e0613481eca6ff095c883c0b5220d340e1e8842d006602bc22a83451a064bdc3f791eb0ef620241ba850d0905340e1e8842d006602bc27d850106ea340c241537d89f614042838c34a6f7017402584df02ca47c497b40eb868a11542168033195a04343ae80eb23d60eb29bcc0c126214dde02a805301324dd600e83b8a6e71a1c2f852c98dbe175c96486faa6e3175c41d8839108e43642f8860f0e754dbe34390eaa6db160c0aa406f827601ba9b5c57f09b54d869b086fea6d3157425484c8a6c321e42ae84a926c14d9e39d90db22d9448e891853c8ea31d4437f5117a22e16d29b2c5b926c714b42cc52718a9a04a28f2d2710f5647929b0c81309914d7e25c86d29bab04ec0998dd4a6bb1a3487a535b8d861b4416d406f845201ba9acc57508954d5e09d80ab00e14d5636684daa6a708a403953518bc2180a3a7c74f090d4d3e10182f0a69b1b848b652fba31e491a908c12125f536062ae9210835f1be46c08876835b06bc0d68748a697176434085f29e831784302485380ba214a322d2e70f2d190632286c10c81373e6e78f410272378a6e7c13b0266373a9a4c6dd0e754d1e2a6859ca68b1a44041844ea6874ba420353418632462a99fc58109b54cf61a58406a67715cc3985339902620ec99bc5630b614a36344928ca66b156c9034ccf999e01c2999c68f0e614cc625384c8a0370c5416d4ef3a036138c779532f83ca1dcc077532d9b0220e2995c6a50c894ca618d9179264f0cec992c7e111454c8e2bb8121029d4c6698c9158a6430adc7cc531f846a0a1a98ec68f03aa354c156531b8bc2190a98cc81b10714c5e8af9158a6230fec02a530b809a4c1600d81ea998f0574663517782c2058c8bb52ffa2ea0cf297ec21d25f70a8418152f982ea)) (q (ReplayFast.packedGroup 6 0x4da2abcc827102a4da2abbc769104647eaabad52d1855530e6078bfb29863032ab9c0b92ae3010c0a9556f8956161c8ac554597561204a32439faa8a52e4419801b00520e7c303556d87321a342f2860286b317849f386f12a660d6439585250e1955ae3369569858e0c02ab3d4df0eda203461f91fb18f955966ac817125612946a6d876d101a2944ab3956894a355945288a390802292a6acc3071ab20c0aab4c56323f629a2ab3c5630ed21f543b6880d122a47ec63d55658ed21f5448a8c3caac70e4c30355618ad2300aaafc281265155760da8642a0631a84818555b8132167a96ec76b25b955362388418957b0c1c18182711579492e2f08606a3d31b849254915a3d21a5c2ef8914a8e351c4aa6555987a616ba8a8d15122d9555eaab868b0d06294aaabcbe30d0a28e2aaad545106652e4304801b0e5e02e2aa9c4a9093102e60a7815301720222aa8c4a921c52af655e82172a9f006c014839eaa9b55342b2855b17b955365ef855f1845552eaa288330c0943be2f090eeaa0354043418685147947ee25491faaa4354843418685147d5486600868b14dd17962f285e32a41552661f868514a9551e187947e8733160c346801d00fe0e64a1a55458d9e1794a5c55438ac61574637554185020ceaa9fc5630aba2deaa9cc09b29dd500e238859ea3fb018c0348093013e47f25dfc4a71a9d13de27b8bbf280654e29fdc55d27f507160e29520aa7742dc7df85ab217d5056a8c830089ef54eca0a84f6aa7b156c616553b982e30d42818bac979b019401094b889ef2f3427b8c56aa73308427e8bb4aa671604a99838707360a6c90b82b103a2548268bd2730b0e345aa9bc6d524794fce2ad85af27e614faa9ac30f25a954ce2c0829b09b6485c1589531896254be25990f8aa5b10041eb552baa1e0c0ca94c171029d549e181830500ce5462a92c50114c1548e032806706095486a8c802b2a3f0474a5c551d8a0e146c5db508994d649cc5304f97aa3a42242d68f96aa3b16a42d38f92aa373e5484385ab2119546615382a90055545e2f281c6aa2b3d8c19b8fd4aa271b8c3708aa0aa23067c0a8550f829e054c05c819ea86b50d422654bda97a0b6aa6dd4db0d061a14522550d89022f12a32c51728c9542e2408bd4aa13177c34b891523a9541e63e868514d1541664e86851501540ea8186830d0a291aa81ca7f0d163042a80ca670d162fe2a7fc58b16dd53f62009490a9f71b0c269870ca64f4c9c39e54638c06518c30554f98d0a29c2a7bc4a509a953d62c69348a9e70c54a7154f18c8618fc23b83b8a9df02840bf915ca9db1a34a0954eb8d1a5212a74d41d06364c9a1ebc55b0ed2208c3b387fd0b12343c95581090d6e1acc33d920704020f5aa73c58b09fe06baa72cad10abe2ad2a1cc4ab2871538e37982a125970c04181866d0232047496547b18f621f6c19d8341062a06041808155040201ac11754e18ed61f641a0533989ea4ce2a6fc5630ab630a2a6ec58b2321536e607868b14f953662b38565136d535e413881f22b153561ab841ca9a713b4a68c81f104d533e649868914f953362b2855b17f127662b3855b13b1532e66e949ea99343646af41418ace0502a16c5892859531e2b2855b17ed531618d9238a9871624a4054c18dea17a43694c8798ee156c64354bf8b1a162462b49dd93ba31bc2b089e693bb156c2b389dca97b19b418050978d9a1b0c84b54bb8afe01fc1cb844ea9730c1c1818271042d52de56c855b15a52ffe5ff855f18cd52d64cb855b1331425e0f3864687af0c5418243d587ae0f541e79096a967163462854b182120c1a251c4a322d952be1b384daa95b43a437c54ab8daa4872a54c213049951be340946ea94f0a841918300a2ff45fc19e517d8636433ca1288770b4a45f2a52d4a50aca159c4da54a597fe15b44ef54a38ae612bca50c04509b5527e2c48827113a343ca4ed18b1a430424690549b863643eaa4cc28121f5525e34b945b237647529f3c71905421bcc3694abda7ce085a55dcabb0ab62af2a4aca4b0ab62932a49c32f0601468634091a125715246a2d91bb2901523e344876aa91b4ae493ad275109901e62c180788297052c126548b8aba15a45fb53e78bca4f9aa44c687290f0dc46a754858e3243d2a41c8190fb5520634b86e50e7551fe2548d4ea8fb0dc469d547b839643aaa3cc50b28ef1b74a3ac30f247951ce187876ca8e315742b4856317e951be3428a24a70703049c1546d8402336aa35c1f51b215136a26884ca8d3162c39d54678ad21d9a919c5d70dbe48ca9fcc30322da0c549fc88769a23182c30283991a2151960c79116a7ff203c40187ff0dce129c2c593fea8c71b3c41954618fc249aa9f2c58b27c9353e36c8d4ea8bf0c5490353a7a74e336a528ca3914a21a0ca2f53bd8aee4ef2976c36325d9517e3b387fd28b5517627c850b18a151663409458a8b7177c34b8676980f20649c54a43980e1a243438a42980f29d43458c06a8b31a143418a408463439c1185457a8ae51644d68565137d51662b3856d17bd515e2b485630ad626ca043c041010d27264e4856d17cd51560c48866a8a70c6c19e545184fa0922a27d0e90dfd51363ff84cea89712dc0928552a673162c99c8ceca8930d742378418a88f421c83d83c520e9511618d8abaa8870c040bb8128a883) (q (ReplayFast.packedGroup 6 0x21e443b88811026206c4078c4d094e162c90584ef0bcb03ec2d84399aa66071414d83d70dba2f942008519299507160e28c8b038a0d641cc838b0d1a294464e4399838a327463e829b28ca2f341ac95330bca28b461f41c5838a31b40e2835907320e2c3468a5119010e660e2953328e230ac36c950114d228e45c041c586b228bc5a18399191e1a341c5866128c6180c03285e303892d0e51784f7aa6630cca90953328e21b646018b8b14e20c3c140876921f6208c18a84f72aa128be1ac8a2f071653ac346874514a31984a3186030c16019408e85e321f128e6187818f28c21c8a517d533145e310c517858909521b645cc8a81184e304a517c3592a66162451782892aae2dac8658a5517ca0a0420095751aa23524519c471083528be14d8bcd28ca1794516c50d053619842c4855b145e20ec2d88181146204248fd8827102a28b2518d2b12a9528b6330936906ce180c3978857a61e05523f5c3d7187d16d62c58c4e86d7119c20d435986b20dac3a294ea8a2b337442d889d2a1114261cf91fa89ef04249d2448185361a34aa5811d28ca2f342f286030c0a0e1487c43d78b12158c36e850b19ba209c44e91fb23160e7e084831527490daea9983d718660f5ca90953328e20d64240839f191a2e246008bc914de505c1b5954689031b645e08a6316f613dc637439f8db20f5ca90953328e20d645e5839f0c9212046028b57147e143c3f544818c920dac647850f26c10e7ea998359053651c41eb8bcb0db254841cf8109090230145ab8a3f09ef1b742879474890310041b584f727f50f5ea99947106b20a6c2da86490902555c52883d714a62ec45b4851518810f5e32483d70a1210045a88be71472145636a85150fd514263248c430a2a1bfc43d949e890316d4324953328e20d6414d86d909024f2c2848c7f2a022dfc3f58a668a134f2c2c48a2f10f21bfc5eb9171182112062da86492a6651c41ac88572a021b64518850909022d545fe8a3d0fd70c3c92c44818a120dac2408d19189e1bfc43f87eb07b1215e2da953328e20d6436c86490536162442b850922e228bc43c86ff2a0628b2517c4a91026209426491fb06ce0424aaa4a2d948e2d741878c2890af192442b8ba7168628b436e850b0d0a0c3c6784857880228ca2dad53328e20d6414d839f021216d4aab8a51145e16245f18a5317622da46208481061e1b5428a885694a330b45b08bdd14961b541879544945f0f5c5178b5117ce28e436a851528ed28be2c48401090213dc9f943d7968a2e6c5178bb508020c3c36a83d68b6b54cc1ac85b494631b645e38a3128f22d222dac29b073e0424a3885b518fa4f2c2c491fb104a20ec2d7950b181d16d6a38829b073e04242da8bfb28e20a6c1cf81090b6a2f141b584811a3231322dac4a929b61b642c491fb104e2034412887b102a1db441d8a510a1216d426485af07a61bfc6094a51946610045a1830f145928ce66f8bd886b30d6414d8a3329d61c1c1574a33aa6629446198a5118da29446018a512a662af40849471146529461ac849b2a66196c5288c2b29b61a842c48b4b187e501c5f284811af6432caba4b4b97622e6ca7e8bae94a354cc55e810928e20a6c1ac865b0db22d2ca6d8a512acd2d2ea9983590cb651c455e810916962f0c5aa830f14792f0ea9983590cb60a6ca388abd02121b645a58bc306d6120468c957a97872f0c5188b49061e29425a5c29b169616d48fd880d1142530a5efc2dd23112d2e5a591fa957b0a6c9d28833157a44d416e95649697536c5ea880d114220a43fe950917a50d661ac858307321a348fe956d070a071634681c505360c1c08e90f91a210d661ac953328e22d2ca908bdf147e2fd45ab829b0db212a4187839f17d61da40848ba38b1a2e76411853c969754cca3883591696555c51c8bdd17362d442c48517061e165c292818f1afe49fa5a5d53328e20d6436c8b4b16aa540451e8b9d061e14243b693ff17d12d2e1ac953328e22d2c14d839f0b2e14940848ba29853063c93f4ba38a1216248fd90bf104e209440a883b2ab24da25a5c6d9145a2d0c5d18685122b0c3c2c4876b0a1a20ec0c7933686b354cc210829b073e04242cb852506b2245460b8a4d1862308c5b18bad0b1a12ac282830f1afe43ca48ac4212a4254cca388a331782298c6358b7b06d61444187891494671b642109521095228cc1b5851127f6353c2008b89061e29ba519cbc916962edc519858d184f0c3c8794359884254cc14d839f021251c41ac8c271766120428b8c291a2e100460e4c298a2e50149f94c2786b254cc21094710b6a309c341868b1469309ea99842128e20a6c1cf810906b216d436c8119023a55dc6138a35061e2d32613c58909521084a389551104e209440a883b0b2e143429280f3099616c407d8f3297570a6c5e6802a8b6b16248b84359aa660a6c21094712a02445c5b08c291756292c0c78481061e145c2da883b1072210c42c90d90fc254246138359288a0cf288bc4212a0254cca38914b222d51960ec82b0a22f1b645188b490a1a0c3c0c7950d222d452e36c84212a0254cca38836b090214248a5891528ca2dfa8a5ca69061e2e0268cc5091a32452aabdcb6f061e295a48ac6d905362f3438c87691a9e1f5425284a7056207642f286d30de2312448a8a56a2e30dac240850922e2) (ReplayFast.packedGroup 6 0x43a693084829ae30d9c2234d6d83922aca6a8c83305612f065e086fe9a93094c8f24a4b949628ec5b04cdf8ca62f1a3fdc6d70ff52fa6344868114a52f5e100822a978f1be45e0d0e91ccd2ede423925b1ccd2d9e36b880d0eda0c3c5404ae385be0aba570c30f10e6465255ecbd717052ace16f913494eb31045b4953514a51e8e1b8836f1749145628a81c50f46321251ec31513f51e8e28a87a3191527fe65087930b2127ee37384ab0b1a0b0439f49f7804a547a3d1cd510d021b5c28a829b0f4627dc2c089ff147a357c53a49f78f460a6c6a88515156627dc08482af05620b740e48b8b157a298c51f89fb14b210042c68543248633ca55ec30f157a2b84a72855f05024ff45f54ae1861e1a0436b8b490ece20343f38d7506ce136c25290e315a214f255ec30f0d021b5c5fa8abd05021ec487d833b10321f646ba87af085e4a8a51eca63147e28f45264ad18b1a2faa53ad471061e29d24ffc9ff16c51e8e14d85150b061e8c559c515158a2acc5384ac58536357a559c5151aa22acc5c54abd86362b42559cab3156f31b42ae8c3295670c3c34086d714eb1da486c8add18da31542c68cf29483042475c4a3d94b213ec40b49ff96e213ec4ff47a38562072466f8a710d022e2c1878bcb050219543d14a3b861e52624ffcb7b102e2d5a4fbc5811a912076084814e87b319541ec928c900735b439f47778cf246ec3a04515838a2af43bb8a430a2a531c40e8597171a27dc14d942d13fe28ec3568a3d18b2200c8ac82af05ba2b8a51ec6ad0e321004a4892ab1ae2203420e836306ca228436993e719e61bc45704a3b838a2af43bb8a430a2a531c40e8b8d13ee50b451d89ff85362fb4255880322b2357c55b49f7988e50b414d818f0a0249fc2d886ad107a207c8ac82af05ba2b4a40ec1c5157a14546188777171a0c3c5208ab314e914560e287771486145440e86d713ee16242ad818f14760c3c5598a5d0956200c28091590b6228f44ff4ab3831e16242008a5f1557156c28091e7218528ee0c785890ab649fc280952d18c527de2c4855b031e28e451d84ab100614048ac85b113ee28f688b883893f30c3c43992a0903b145414d86d7038a1ddc5218abd103a159451e8aab1abe2b144fc818f0a022f1a555c31b0dd233cc90388a12af6203c8c14a3d947204ba40ecbe9147a162c18782af05ba557c5594515a2960a6c2c4851516ea12ac40191591abe2aaa401c6e70b1220744018825114249cc1cf873e8a2b452c3bb829b0bb22f0420090f30a2a357c55645158b1207143bb8a4329220a6c5e68abd056a1ba45b385811d7204246878829101a1ff4450867b0a2a1cfa5b3cbb716ce04243788bae97830a6c5e08a9d1abf0b741574bc196a612ac2c482b522b22f0440181091142357c9d2514b957a2e02879c50d102d1dde0e287771aff533c342868114ed1dde6bf8109157a07143bb942d171a31d462d86e724e620344508cf30e7e53cc57247779afe042455e8777025e28a452f8a6924e6156c0c7850123cd42fe99685b08eef1b5c6bf8109157a42fc879855b1a2e0a6c66f82af05ba1dda88bd4c929c543ce187876b0ed2226c41190dd19e643cc9398499159a1acca2f94e2a1e731340c7850124fd43762c4858b189942fe85f8b77170212ac9398827101a207c4509159247253cc5564abb8ac62aea097c589025d35fe14d8d7ea17f1624a7f4eb9829e543c050817122b935fe2c1952a8cf3176433c4d198d2e29ea55ecabd0242346436885772a552af66bd86d1157935ee2bb81211a3e155ca9c9402957b04841838833157a44d4a9c82dd1ab135462bb81211a930a6ca954d198242335468f84112a72167a21dc57702420a6c9d28bcd1ab253bc0b885550876054268bc5630ab630aa68ac5630ab630923bbcc4d14d22f1456b84fd01da063c9358777020934465c68b4f17020dbc25486552919338605f8154976f2edc5b04bd78a1a2f5a66fc58319bb14846ae4a31a9be28c230ec1e30c3932363ec87af045530c65be830f14c9309e246941e980f1334a0c92b897af55e4aa947778eee1f6a3fdcc070ec91e8e0ff87a30f610f6642687fb07b12f1e187927e902f10041b8936927f6205c08487fd28da0c1a5e1c58109ba0ac4022835b07412efe1b88bbe948751645214bb7953e2d7c2558bb6975f1c64a5c8307004a2eba5e0ca9d16a62ede2c394d724e52ec61b083c0975f00a425c81c297533ae479480fb1f5d28c661b8b691462294a5d3cc2514962d84518c6d71471145e13b80048903145c2808ba8838b0714090829b106644d451894eb09021c1c3a24b9b8a2213ec5db4a31838a54cc14d8121060e15dc38c8a310e8a1cc455e953925622d2eaad819e957b15dc2aa8d1527864eec051951094634e9414d830704e220cc89a82dd157a0cbc330817114612d263429472968743748b64a518dc2338227bc2810e4643ec3da831509ee08aa517c0db01e928b698c85ae8a2b0c5427bc20119dd0e663ec926a86b3534486141c589ee1a341ac941307320714645953329f21b7414d8c331912144c28a44f7873231b41cc8c8b09ee0e661cc8359038a54cc5178a511856158c5164a518d1a504c2c483d7280e4d2444e887b187a146432892be87330714a998399145f1fac63e4399aa6651c40e28399145b30ac28586dd22da))))) (q (q (q (ReplayFast.packedGroup 6 0x1c342d081470c9211c46b8948c978f1d0c29191928cf31b5c8658509183d0b062c682c10e76042444d8679060d0b06373858d09560b0439d4ad38e86148c93e4a4b830615f46bf8a4b15a6538c18a8323064a2e9c5c08a690e861b5c1878c4d0dce129c9038d4f0b0a0dbc9f08bc495a71c640c1857d1afe353421d8ad30de231f45c08a690dae0c3c3b5876711361ff4a848c7a95a7060c2be87191a9a10ec6bf8c7d03061c642be8d4d0876292c5c08ad3177f129c6264ad394d20c3c6a7836f03061d0c36b82b103925104324870d0a462f12525c1830afa1c646a686d715a6538c18a8323064a292c5d3cbcd030604848ad80a70822164c9ab4ad3887630aa532ca650aba157c5f34a65985a15a45fe4a5b86de19549464a4f98822e5c608830f290d27f66278bbf17f9163e25484ab1841125e24b848f014d14562c084d68a1316342c741c58a0e31420d7d2cd21c5060e0c181af038a32120d7c183038a06bc28486ad18e6145464a829b056220cc0848a4118b11ab62c084af0242242c2ab8471179114260e28515030606bc64a8c3722960f5c63941af85361ab40c181c50a1227f438e855b149e06bc62386dd09fe45b443c887710b24364a84923918e20c5437a92ca949f158c0c181c52246345460c81210dba4fe24fec6ad030607144fe81af149e1a1452d8a65025e1b7427f8bc6949f27f40d78581179a1ab436a8183038a3ae40848c770a3248724fec6ad030607148918d5113fa1a145278a5b14ca129c36e812f174d27f636a921d1cce30c418783d7149d14263568183038a14240d789fd0e4252dc2ad8b7d18a6311a4fec509035e1ab40c181c5056220cc0848c7715a651bc34289fd14b6299418d89fa95a7321c6238b7319be2b22284c6ad0306071489185090e42158c5b2917d157d14260e281830d5a14243428a4f07ae35445324509838a060c35691230daa35447338ad30dc645b491e912d10ee30c42848a4ea247517427f8c1895a72afc1eb8ad29ccf2d941eb8b7c990f1b549bd4c77986229045b9830f14b51ab60c18515038a0a6c15888330242321c63b810914f21a145c78589061e063c51c828106821ab48914cdf8b121ba4679831b1136481c41286ad0931060e14d818298a713fc8be4bc98b02136c0a98439278929be2af8c009207179c9c647b18d02226c44e8847103e399c4818d748b1f12ac3b69437101a0c54a08853c8307060c66f86dd0b1e460c53782b1106604846358b89056207243448581061e1ec427984dd18a60d9c5e483891802194c2af91308f630c3c2c0916d10f61ec28ddd4c10055406e40d90d909561634277873f01d2406a8c1ccdf0d0217648b8c6dd05620724528458f8306163c6454a4d82420c0a2c7ccdf0dba060c2c789010a2629322c7c58f19bd445e2c68b92a1e70d9ca7b50898706136a6bdc045074200a40ed4cdf8a2a060c6474c8d8dce03b46798c7fa47e13ba5f4c6bb0a792f1e2558ba7a2da2e4e43c8877104a4364a4e853c903b20749394b838ca6299a33cc20110b219e25bfc6810396337a480c5d90d02240255dc6dd27d9299ea2785f2946348e490c889c92070f2427641af895e35ea0c1ca31030606bc1eb8d51120631f2518ca31056220cc0848a670dba2aea5a4c30f2abd2aee0e48a41157629743298519157b1a045e34abb9482156c36b8689157628e45ba4abb8d1217645284a6794620ac42c088330242146436e81c91576299c3408cde95771b748b6887b0d122aec5bf830f0f630a043d84abb8d1229d636e8cde94a3194c8754a4189fe294229fcd7508022114411853e946329042ad85150562457415786d714622e5c51c8a7e9463156c28a915d1066048408c810903921b5c2ec8a750be65104422882324e628c253ac58113ee16242ad915d05be29d455d818f211254948f34abb8dae0c3c5a48765101a206429e8d75094a52ba53ac64f17261bd4535c0f316f227ec18a94bc94830ac441981210a2a3202518cb79061e298248acb83061e29aa481c50b0dba1a043298bc711d70724698458f8dba1a04329925b178d06be4818be9038a28c44818be903061b740e28915035e156ca4a8b61031e14648b69461110506be28c82b517d21b7436a82e10ca61be492c887910ee220442c90d9101e339c5d385890b1e06bc8c585b10b5e1a6c19a815d01660c844759286922b146436e89150ca6432c67849158e42156c55d917d16c1240e0c1851502420c0c18a89030ca629d2481c121060e080418183150dba240c2c2865325f5240e2bb81210aaa14641ff93a69203194ca3d4183830614540e28c96830714540c18c8e8e83323419d45098b12158c86c88230a1245e20c6c371289a4e2a0c1d1170ac60a6c5e68515030629fc515850d031e45c4535858921e616c4523883b0b06209452091fa8307158c28a915d0dae45c40c18b97122a31fa0c1c51522ba1b5c0c185631471060e2b1829b0a2a457448189011706162428690f3031a4e946778109040247ec55e8829104a0dbc3fe883b030619e20c6c29b0a2a2e0c879850d0b1224044818563062a460c08491fb157a2034412836f114220ec3a081838b6216bc34d86990306063496351838a2a0a6c8798b5d0b062f3475c517185362f3409085771d714576344868114fd452e14d8d518242354288bc5151885) (ReplayFast.packedGroup 6 0x5425b3c4b70aa52d7e36a84f924d12d369e8934894d729ac5b64ad38a262b4a53fc51314fd2d161b3865313ef1b748d04827830606ec2798827106615f426e839700a5209e0dd89f71122209a4fbc1bb104e27dc529c6dd1201209e4138a5303752246289889095a7141c5af4a7f8a0e3052207c40f223d294e279818314a629d662184fb18c929ae27d8b7894cb0c8c5d34a538e86461a207ccd1081e44a2527c51b0a262eca4fbc5130a0e2922448c5071839140e5a2850316bd2046254855d1021209e0dd8a53104e27da288c511112127de4fb85118a2213ec5de49f79766141460f4891984214145da4827837613cc0c184930536060c4fb85cb104e356409085a1014a224415849f78536060c2be81931ab20ac40908147112202942d085c90e5633442254891865e33a467748578dde12ac200855f0b1a121ca68853a906715f46ae464b8402192a3d8c1210aad192e1ff867a8b8b025c04a832e8a830d541de448f8bb219da21dc55f13f50a36373901a83770a6c14682b11066048408c81c9179a060c2be8d7f037610ec247939909ba1b0c1b380452596192c1a98315064629d402984911932150486f83b719ee172a2a0c6cd0d864382247c29b051a0abc21d81bb1afe0ac40e481830afa147444886530dfe299c43c85d50bb2175c42385f906ce136c36184b125960b1ca788c988877294c14641bb830615f421d81bb0b7e215a0ddc43b03060a3414d82b1106604645298d5f024204240e48bcd0afa1c6464e81bb091e4e6426e84a50d860d9c9658bc31aea0c8c422884f10461f8424885cb030232048718a4724d62d72247c29b056220cc0908a531abe060c1578d7f023204244fb857d0a3a17140aa804103b600a40db83a10602136c18a82cb094a3204247855f1825123e24789fb08022fca0ddc183051a0a6c158857d03761374022838900a506ee14d8183051a294c6af82b110660484640843b0e560abc6bf81c90afa1c642e0851d297644fc1a981db005206dc0dd8301062a0b2c36994f109a61ec422283ff0b1a525c630448f949e150221dc29b03060ac44198121023215f438c87310d2610ec2d0848f14ca235c2e94a6588760a6c14682b1106604840c18a530232168423a84790b0a1c642be87310d260abc6af81c90a3a16ec448815500fe110c1a984db0c8232743d8c4a519362f6463286eb0f625202527cb6714d510ee38c81830afa0a343988693149e299421d815494cb0a6c1468a531abe32741468a5305360ac44198119241a051c15781830a3a22440908d5f1afe15f453f9429072e1b0c366844725960ffc8a08315058e190c5324a7f8536060c1468a531abe0ac44198119241a051c157851d112235fc2be871906a6076c01481b703760c0418a82cb0da653c4269844707fe2996a4b8c9a94a7060c529874314bb0a6c5714a5385360ac44198121023227dc0c1857d0e321cc43498a532732137452784b1072e16845d580a5036e524a529c29b055e060c28f82de949f137421e85c8890f16342434a4b89522efa51ac0ed1e150a3614d828c90cb15742b48bf8851b35fc1468d5110c927f6615855f17c9219643289fd0aba31f440b8a6893fb1b5c4fe8a3528ee29f251ac5d9056207245c149fd972a205c514491583920dba432cc3f14aa205e36e8b7e890f12ac8ab428d85360a3221dc57d0e62110495b43d9a4c2121a146c28d14860f64621914b14ca21942c786d70876205c5278a7e8877291c5f98b5d061e10ea432c91513f90f660c1857d0e321a4c6a6428d851a0f62413c1192a7120465ce87688a131b9c63f873a8877157428443d9a2ba1b5c62183d9190215745cc8a8117fa31921ecc12110660c0c1838271174e0c941b7c2df05590b0637386e9159d0a36160828d0aba30fc2ae8b6b14aa307c373858d09560dbc5d983d903961ec21eccc1f0dce33cc39f94f315850dbe0c18c1f095616343a18523191a461c561428d830615f438c8d4d08760b046bf8c7d0e42060c2be87191a9a10ec3a18bcd0bb230ac1468b81189a2f1437384a706de0f64a718323064a0c5424b8811256e161439f925b0f6120460c0925b1aea219442743d9830631345348b810e862b5c18d8c8d0b0a204495b847d07b120460c091950fb2211c15881c90bed19e6992873c851b0a3434b864d18f50a363a1857d27c22b4c0b985a108ea11e423884510926148c1e184210b460a3485990b9216202d41a58483080e4b9c403428d8e8615f429193e115a605cc0ca85a1014a11e414690508c9b1bc45e3443b824210ec1818323064a2e9a160ca4b1afe0b0436b81830cf21934379882714fa1b5c5a6836f28fe0c3c5ca464d8dae19e4254852d175e04245298811146a193452e481189521b5c5a6836f28fe1324187881117462dd25a6cb4d17fa2eea529c1830e86148c8c288268cf32da45298bfd183919362c6836f22ca14f2160c1831afe292c33c8bc90db61bc437988270c9a297c68c82c08c9b12a436b8c1106de51fca46830f0c9a2e42413c4a90a5a1d0c2be849327c22b4c2c281731ab21684084814708e214f42238d29104d2f260c18d7f149619e4254852d175e042408c8bc9185a297c51489fb062a0c6ca718a00985b14b436b8c1106de51fc1878d1098232d3c5de8bfd861e14225e4c7430afa148c24993e115a6)) (q (ReplayFast.packedGroup 6 0x1daa21ac435017a119c24e4015895a00528e3d1c70be1532e3f687e4999f02bc9c68427199d33e63718cf8985f1464617538b806e4e2aa64c6f505b50bde10182f68c3b1bb430e545186120c5c178833b04025142a61c30921f506fe0f581bf055952f60e5934aa977072489a54b79a764efaa4ec213060d223e00d888ea9331a3c0ea8f408c0b1a3c3025495817e0662a49c57f072a13528d7c479235d38660bc8e18a597078c965549182c205640b28ee0a6771c5c99d53498b124d2263fc6e718fe1cfa8cac4a70dce48e42c584f518fd00ee01d9194a91f406c1ab8010a91b12ac9094aff8d1a182a554caff063a2aa2a43c15d01661dba7ecc27304391f1e17883170f8d3f467e88fd9205e07d48004fd19fa207ec0fb8fee9fa33f440fc8fc89e7f15fc26e40c78b92031c2e64de18db215ac3b54dcd9b9a04e40998de09b9b373409d8f3ea8ff51fc6ce4e75803a0142736cda31cc604d473a4e5d9cba04d4736547f9cde04d472f547ba8f619443298c90a8f7325c3278c9aa8f3195464b5283a506029aa3bc023074114fe2af853ea8eb11c43b041bd837a18a40f6547386aa0ee2768c15d1da151c606d80f8a8b30064a2c5463852a0bcaa30c179024d517e0be80f6a8bb017c02e8dc49c5b11642318e2ca8b3009c1d0538581f6365a3d9c42d25824e143d98762a8a73a0473c81f71d51329e0618ca6a7131c343959389051d27864f0818f1339513e3a185d29f2f3e5ca8d544d92ea078c4f054458bc2196c3025441837a09bc0f55437a34a507e01e9417812e013292ec0c124b9504ea87941182de053aa02c0bf033d4ffe07b80f5012a006402853fd88de0d741e053fb831e061c4ca48d38796234a9fcc3572a990afe0238049057d4fce13b81f0a7db144c2b59536a7cf114c24253e18ace49fa518c4ff146120ae415873ea7ab11c420b53d18622514a418c5910222476c418489f8ff2227a8b5c71722d54f2e0228fcea78b1d0c291870ca53713e494d8d06a2c31ba48b09178a78708440c151dd82da019406391dca77702d424241c1838207ba5d8d34507822ec401482cf03dd4e9e23092f6a723115427192f6846f030c0bf8236a71b116c1a583aca4e3035c938488b82d2222a9c5c345078e13141ba537b9f063dec2748ed4a6e315cc9c85367871e1a3c94953618dce458491c5357a3820792996d3251ab94b362b2876aa5970a5415d512fa25e4dca251c5630a16128a95fc2930e914ae614a831705754a860768ef4a53721e4943c813266149f61c78cc4a4d30e3c949526384e6070c97e52598c72314a0a0c311028145de2bd93e080df00bc03751238aee448a2e8c0830ba1123e340848e8f6315dc3d84d558d224f52691c681257102b63468d22806302b40184b678aee2d9a662c5731aa91e6e38c879a81d7011c07542a7854e0c02224c6e526e1111e0ac9176879f0574662437988921cbc2234035806a0f3c1a285ef098a0de291fc6d7291d35ae2d78d6b0e7d48f636b876aa463157c3b24fb19f6e109c7d8521d839217e267cccf90df546be13691aea43332743418c12a31f463c37f520d8b1245e27eac06500c63f528fec06300d211325cec06500c6024c04d8b9ca3cb1b0c36280e0a32b02dc04451858bc60e1c3014003815a000a484c5070a3624228c1c6370da545f637a864298e30e6c6384c878aca321a8b2cd0502e205dc0a8515d812e4fba8adc16d233531be152919a8b6b52fc2da8c6ea2af00ac08e9526a29b16245c9514b83b2345289fd3a502e23562878c29921e1414e10183a68a1f0b4436945038a0613e42878b4694e7549453950218402042417a4b0b870e12c426d4b0996122c9c2af8b0a9613156c2b28b08a03f019403383069fa73f4c61a856517cd3f4e2b1856918093f367e9901f1c0608a47e64fd58126026ca884fcf80d2414a70cc17f0605089e08e8152844308848108e19044e3f526f9c31705e508866f98221045238326f9cdf3044a3f3a4f9c31b063227ca899c31905e50a1e049809d050d44b6062819ea247047c0a94b67823e2d9a870c03f00a52e9e14f8ba6a1671d6c44bc033112d42c614d82aea12705dc8cd505386ae00aa828c2710439082e339820a8f3700a4012871723361e6c051901ba5a60042785c363082d3ae634a832a9ccf0c3caa04d718d0a516a08bc117029e05bc0704d5f8daa49626aec30906320cf26a8c309246134a62098444974715dc25b811f17463466aa68556974715dc5d185530832047c8994d1598e60aba5ddc6f518c21b4a557cbbb155d2a1618c8a8496672ccc2c58b249a23063c9354cdf8a32547216cc2d9192b036c3694c779cb61812639c29d053e00aa638c387185931861518c60887f010c21f4c61854a00aa629c27703d9313e289851917592d0e36e8b4298831b749b34aaf960a0c745574bbfa80a2efa61bc585174530c618c83090e7e498c17a4c2da55e0ac414e802a98470c5c18493d694d72b4c5354c11a0a6424c19b8fc297fb16045fcd0c509ad2f3615982b105320b7a5e4c1d5049d2f1e041926497870c6494d4bbf982e163461144818a1a120254fcaf5063a2a7a5ddc31b06322a625dac7c111392ebe2be8d4c85831b741604bab82e6167a2e8c5830ba12e9e8cd814c974715dc2a84b9d833e05325c1c29516ff078c8a64b7980ee) (q (ReplayFast.packedGroup 6 0x1684296854d1b16443c17681148017059c02382b7001247bc3dc8799001e0792004c00900164cbaa92c25104d209ac6c88d9903560adc977c1e50ee64bbaa90c15b02ba36241698d98aa3f18a4a8ecda70132025404b809325d6151264ac0d919294ab622b92aca8d7030c6d053639b2e47346c7531591723652975c0c1014d49c66609270a4db017c12e91eea23b095412d8d9525d6364a87ec35b21f943261d790c90c1a184c6d48d9102d6314a86ac0b5078a20249f348018f7643544008d94a1ab43546d28cb7229e366c06080b308a64de40268da30032234c40491eb27224a046c450d5996e453c05984530b56120c40491eb271a137c9bc8da29003114c059804b00c206f44008da502be4ab24afc6a71b512006400815b02b2362467a8d8a900306f4025806108a602cc93d92e70fc6201440080b32a1a368a400c3fb2286363c45b8d9d1002168c8da80551b36025404c936325f122de45b862d28d520062298805236a366c8a783c5090506f6128825304aa09646c98d91037a36a23ddc3c51b3600fc1e180528f6f0ebc3098da68f2b363c2a2c1fb1b290eee04c80c11b2a0eec1f38544877700a41dd862d0a8b07ec6d3423788c208dc6d2452591ae07d46c7440b833236a413b862903da006c88c41998d2a06646c4840b0a4a3652205ccb71b36118c20593871b464bdc3fa91c1118e363c9368d9104c6185c0d281e5056e257c6cc4525817e013405f8cb51b36102c231801d270e01546d183c307f24bdc6d091eb016a2024242848908423adc2d3951c833302fc0cc8da107f201520cccda9017e05bc0cc8d952232005c29280a52215149665192e51b221e746c941999b52118c20580bf196a366c1a287b7075a47ac404847d02de1eec05a93bb1b46122475b85a30b4e06646d284710b3a4b842a281528817149427184e90816368c6d2937908d636543dd8da08a4b3624273c16f2629102e05f84e309d2368c6d284e707f616ec205911d0a4a160469c465983f6365498688011b46139c6cd83450f6e36a4142860f219236543fa88c70f2a24e432c8d498dee2f32400c649017e0ea423e84f30fe20ff402a47f1807e44623eac0b509111eee14293871b4d1ede1e583c51b46139c6cd47ad859a365a2ffc25f0f5914be1638d9684470d2c1a38d9d1b360f7402b400d83f207d46d38d8f001a14bc6d0400d8c2e118c05a82851b4e450c46b8da31b1a54341e5880923d60ebc1d883430696003426f8d9f1b4a11c41118418846f116c22a8d9f1b4201a411b4431884210621a7c1f91b4d088e0c0815b02b236246c5936d24e100361a58d9f068a366c0068343050a369c12c80b508aa012c3b79241258e1f3c3e987ab08421224111869f0c1a185c6c8834f1b4a51d42a485ff1b1e43548fa8d92869f02d424485a71096368c2738d8c844715941a58345069e004c00680b508aa012c6578683086220043f887d50ece19ec111874b06123522142c259016a115402583cd03f207ec6cb8d911b1e235c8e68d8d1b32057414290c9068600341a5937f258e367c2d584212a390a163db87bb03f6363c6cb88d71b1a07e46c891cd1b32057405a8259050a087c22a804b23d647bc02f866d1b251eee0fc81fb1b2e36446c788d7239a363419b8d988f6f183c1e680b508aa1edc3dd91eb0f9e43241d893bb09120d0c1a5858b0842367ca8ed54d1b4938b60ab80f68f3b1e746d38c4f83ee284e4638d8e8f3b22e41e18cb71b360f9c1fc8d9d1c5a185c1a2879d196e366c060805f04c6012430b883708c60d1415a80f11b1a365c5098d9900aa0f0c1fc83af129a3682312c7391b4918863128620962f01dc0aa4aa98a36313a553cb850a162d92549cb6506322c5a548ca91154e0c7457e4a9186360c6454849f595520c6c18c8a9293e727cc4fa831d1409546e76e85a71dc12bee552831d15f53adea8d8eb708563682a8dc42d0846367aa88c3452191543622a85ad07961222a81c01d077553fe21193e70ce6102640392e708114f9e21193e6a9fb49842425321860e05dc180516382f2151c0954d0b9dc64c847b8453b8952342c29d4a8f86320c6c5474e5981ba049a542c31b150904fe09f92a292af0c3c188895696bf0f4c85448b981820152455c8ab117123ce3708b5e89f3129c27c84ca91cf1a34a7e48b380c601940a688b311ce3962178d0cf22c60bc2455c8ab11f623cc47488d5040601a4031806700ca01b47048dc50802042c4714e6d9baa39b2a7ec57f072a47f2a7bc5790a3a34aaa79c51d273153be39194e58fc23572a71c72d1fa9248e2b4855f1245537e34890f4a9af1b14367863ca9a31a949cb54cf80c601940a6809b0126067c2be9216a90f027404d948691c3019c03288e0a8ff116c1a583389b9f373ca3f49399b1e17bc6cd49239272248aa43c88706594d0e1a5845b079210ac9a183ae8673012c0578338a51347ac1d7494d8fee521a443c06700ca221a41ac83525124bc2473c8c5129a080c47349399e7624e2a66c68d0c054d562bf839526aa02b2a5ac6830ada1daaa56d4ad1a455056a0a8b270ace2612a0ac5610ab6261a5bdd4b50ace15845bd53d398d6084ca0a45c1895e0e0c6b085c11a5131ae01581252a4d29bea668a6f18d52766347839b27a519e64ec89e30ac231aa256c3190cf2357224ec3130ace) (ReplayFast.packedGroup 6 0x11e42398da51b3e4bc4176845e81b7083c12d8d9101b6036400f8cb1112618846d38cb582ae07e465a48938d4e083a317c20f0c4a035c6c5816304b63644024805d01b603640478cb11942224c22a84531b3a367c31793fc9127083c06b8d8b02c60174047825b1b2201243128ca1003e055c22887a9a8d6029a312c01f02ae02a44af80a708da3682107c01f02ae36a410780a912be029c6d0846b0c49117e3d68d92841f36a406b8d8b02c60c5412d8d910092017406c808f0196009c01287ad1b2606ac176845f041e19cc6cf87a919421e0408a852d225218923d4c027003e055c228845908c610646d08d9d184e224a22fc05d011e032c3d491ff0f0249ec08a846308be14b46ce91411b3d1eb6181821c84b71eb412d46a98c6618ec36942d585c20872169c02503d9096e01281ea811f096c128802503d6096c0478da904ca4e2212ec2d301dd023e12d825101960094354846d08ee11e42398da11b3a36946cf808f03e60ad43dd825d1b1213a444582d3a2724e3212ec02504b6094404781f31962035c06d82d505a63664931955a811f1aa423b8d9d08e6367c1a584791b4a11b46d0825b011e032c0138019003e32c430686291b4e0f341d787ef23b60974170951925e23adc06f8d8a84bb1aa430684731b3e11e46d284771b3a096c12880cb004a055c10e8d9304ba36641988cfd056a33246c446a984b6094400f802502ae029c354821d1b2609746cc81ed2a3e4d8a354c01f04a2096c0138019004a32c4a8c86a9223b07b475bc63123051aa601382e104b60944065815701b612dc06f8d89083e362c6cf86a90c1a18e46ce88350f6f16846d2425b84a236441318da904b61a92130c4b70b41096e6c882611b3209440ab832d04c636a42398d9f08ee36741a584791b4a3adc6d0825b1b2609546ca82611b32023c06582e105fa362c29b92f10efe1e148f5809125f2366c65b87bb0f6d3ade1318da902ae11b488e440988b211f46cf8eb72a8e19cc1a38408a55b057c95650978546425ca6052ef84c613a430b92eeaab709746c9555988b209948f7555582ae03caaa9c4630c2e0eba666cd9d0786554c306860f0c2e369c6c883fb23da368c6c78ccd1095554e6ce834508aa0f0c1d791eb1012212aaa6cd9b1b3a0d1422a804b00d20f0c4af815708e255346d481991b1a03049758ca325ca09ac6c88d931b32185c0ae928924d9553623881572a9709b4975450f854a036c287554792be11f46cf8eb708a6120aaa2c47702ae09b450392ea90ab18343098da707f62152a9cc2792a6b055c197522984da48a29bac00d1b29082e12f820aa617030c02a48b7916e4b268a18d8ea3b3055c1288259196b4bac6ca4c4f83ee07e46c785331b2914968e092da82fb03fc6c641578a4a36340ab8d9902f6313c6c441578a4a36340ab8d9d014602546278d89261605f465a8da4989f055c6ce9375221d257e059939082af055ca9a48d1878a23420abcc4f1b421154a9c8d8902ea362c02e815725923644024816f1b1a02cc0bd8d9904c247bc8f5817d1b4a028c05083c310fa368c26f83b123b218344af5539989e368422a92c91b2201240ab95391b4614946c680b32a8a13a46d2817f02f236646c5826100ba47bc8f5953510fb0f0c1fd83f11b4e21f46cd5545989e36842928d8d016611549648d910092055c04a95471b3205dc6c5805d2a8a552c8f791eb260e0ec2aa5d2c91b22028c131825b1b524af46c95545aa72368c9648d91012a5512aa3cc4f1b4214946c68455016654e46d192c91b220254130800b2a8b184c9888da68a4b4b242925539a59203fc2928d8c989f4b246c895391b4e313ca9c8da7259255060fc8d90aa730fe4a9ac09500a91f1e18487c68387070c10e553381624e460cc8d8ca71314bc6cc537581460254985c3e526ea0142964d2c91b120254050804d00361eb40f552c9a5920254050930aa59306646c68095259203fc02a83fb1b454b260748da70f2636540fd91c91b1d32d66d18095014206646c6804d01fe006c6c48d97196a364416681ea996b368c0cc8d8d01fe36240ba8d8b012a013401e8d8f04c232d40fb8da6996b32d46cd805507ce0fe46ce8da101664b22982c4e907614bde15a81eaa19351043d687928fe711c46d24793818201346c481991b1a54846d3801d005a00f401f893925ee366c6d38da107a606646c680c100aa4cbc1f28d9d08aa0d1486487ef0fe61dec3c9837708423adcaa6841d1b4a14b42d584e90b214bde0cc8d8d194e443a666c039068a02cc22a804b10121f3c8f5939125ee0ebc6c484df0c1a36948fa817d1b26017c0d3825f0e8e1dbc065952101f119661a583ae83334e246ce8525260a36640cc8da7140e02fc46b8d8f03f619646ca8da104d24c2466686251b514e2629281991b4e02fc6cb88d700aa363c1f281fb1b2a4e0c1679389179954b639c8da8a1ff0f8473a90fe8a4b36440cc8da70a4a313e6278d94a61b07dc6c7440b83f236520ccd52d1b3a102c6c88199261a36a2982cd9704ea0b1c9829118aa5b0f9c91b530daa5a07d49868d94aa5b235c6c7552b8c1a003c6d082771b52549e05280a10e7236942cf85bd0b724cbe6c6910f81fe368a007c26f1b26017c1348d9504ee36a40238251014a028405a84590ede49ec3e991db0d3e19cc39c8d9f1b4a)))) (q (q (ReplayFast.packedGroup 6 0x43e0048d91056a036c6c48169004a07bca9581ea8013036c6c48009056e08dc6cc4009821e365422f8d9d022a36a430b822301b636240b484e9011e032c0f980090f7108de0878d9508be367408a8da90c2e088c0ab82b5065d088e22f8d9d01b63624065826704d6364c6cc82b7081a222a08ac10f1b2a09b408a8013801e362c013802500be01846c980131b3d04560878d9504da189406d8d8902d2117c6ce84e9011e032c3dc82b5056e54e46cc410f81b636240b4845f1b3a011c04780192a6606646c681151b52043c10ac76f01fe1fdc6d181ad90fa014a087c02500be364c0878fd8822b117c0068d9c821f003c6c5845f1b3a036c6c480cb05c20bf46cc82b711160bac663401388e60874092841e801f117c6ce80db1b12011c047805d02c2004c6ca82152a6618340078da509d211843b787f7260a0ecc1e1834521c2366a007c10f1b32004c6ca81ad08be367411b810f1b32007c0098d95035a055ca99825b014e036c6c4816100ba011c04780cb24f6476c00782b506620b841118114801f01740078d9101b636240b080131b2a54cc0fa8d8f08be367404780cb0f72138c0fc8da32286369a087c0131b2a003c6c880db1b120adc0874013802636a400f815704da1894975825b802636a406d8d8902c2017422f8d9d008e023c228847308f211b43b78d9f1b4a36843fb82d2842b004c6d480db1b12058402e845f1b3a011c0478d952a66096c3b787f7042a11cc23c846d1b3e36946d082d3869613a43dd83ac842b055c0098da91b2a06b400f821484b736540d680131b52007c0ab8451042b4bcc053410f835a54cc01282150c32043c16a8d92844714b4202421588be367400f81570c5d06b6a9980131b52003c6c880db1b12058422f8d9d0196055c052827904e636646c982b705da088c30c811508c214b43db4013801e364422f8d9d26ea06b4052845f1b3a003c6c8861701b636240b080cb02ae099c1358d931b3206aca9282ed056e4bbc2718837002636946d1879712be476c6d09365022906b622f8d9d001e364430b80db1b12032c00f8157035a0854054895f03e6029c6d082b708d6119c6cc8da51b3e221441a421581b636240078d9100260adc6cc81ad2a69004e22f8d9d08c6036c6c48161011e0174023876f0fee49048e0800f1b22185c0f2800d002606946ca83af1b1e0f0c29941ad88be3674231800f1b22185c06d81091b12058402e8047011e032c00f8157195e0ad415280e1094a07cc920876f0f7247043fb84e909d600340f28da51b2a004c0d281ad05d20ebc3cf8da1079a07fa0f9c45f1b3a036c6c480cb003e055c054895f014e368423584671b4a33246cf400f804a003c0f99533270236520f9c109001e07cc012821504de09d41348d931b32365412d8618842b003c16941f388be367406d801f004a055c228846308c236a46d2827703e6029c15280e1096e1012007c025001e09d429781ea801f003c4af95331b4236541348b20801f36641738da70c520bbc22f8d9d1b52118c06d8d8902c2017404780cb0f72138c6d1800f26f23652007c0db1b1218346cc82e71b4e18a46d482ef08be3674231800f004a18646c9810f05c2085410f845f1b3a118c06d8d8902c20174023808f06321d2a087c45f1b3a036c6c4805d02c2032c04787b909c6368c2748da5008e49ec8ed83cf021e363409883508c33117c6ce80db1b1201740b080cb011e1ee42718da309d23694023927b23b624bc1768131079e0d446c6400f82c2003ca938da085df117c6ce8da908c6036c6c4816100ba011c04780cb004e00940ab82b505de3654a9981eb288249ec0528d9323b60bb408a852d083e367c97887b685cf042422f8d9d01b6007c0ab86490c3209dc173862f88a211543d442e781b6117c08486490c3209dc31286311b12058402e8d9d008e023c06580270032007c01281571962328489b82e71116369423c85a1096e2eec0f54619a3ca535c31e86cd01c111fe06e80df0d51117e23f845e8c2b036c6c4801f02ae23740648d9919460adc6c8445f81b6009c22f83bc88ff11fc04c8019076e014223fc02708fe0ee20bec19902f911fe06d845f9b1206641f2932e881b1dcc96d42ef84d20b9e01292f684b70ad40f742238f0608343d581ab056e2144140873281b7036c107c097141d036e00f8157041e029c06d8d991b2e0b242e2420f81b6366412d8d910092035c6c5805d01b2023c0658019003e32bc04c84510c5e083c6c982231b3a21046d4847f08f211cc6d08da51b3e059429b87bb069632848f7876f0f0247ac04892f10222117c9c6840d080e0b9c17786150c3219ba420c00d1b2a365c18389ea8447096c6c8862f041e364c22880990092035c6c5805d011e11d423784771b4a367c6d481650a6e1dbc0488223108119be272866f253d18be06d8d9904b636444af86251b4236a42348d9d001a31e46ca420f81b636641078d97059238b2107c4510132096c6c8804901ae362c02e808f19421e041078da90c5e11bc6ce800d051e365222fc4510132117a317c0d71b160174047845104b636440248ca10f02083c6d491ef23d602640658019004a367c10e82e125e2369423a8d9d0c2e0d2c22fcae9075d083e065802508f211cc6d28d9f05aa4bc206dc0d71b1603640658025062a083c317878101b6) (q (ReplayFast.packedGroup 6 0x366c6d185ad081211bc65185448193014486395028027030c87f400d811a369c0878d91261a03246d080131b3a118c0468da7233e366c1e48345075e1fd48e0810f1b22069c061800d1b2a05f46c9879d1b120adc6cc826b2729069e061808d1b4e4b6c0fc81f71b2636546c7817d84ce4c7a087c17d1292004c6ce8463011a369c0648da1233e366c1e48345075e1fdc02581991b1a47d46c9825f034e54843b795331b2a47b408741a7811a369c9d693a90f2905f60098d9d08c602346d380c91b42467c6cd83c9068a0ebc8f5804b0d2a281c0cc8d8d0012055c320817d007a06d401585e70c7a1a8c37a8d89249251048d3815b1b2a364c6cc953324d905f634a808d002619046d38d8f021e43242a2411584b247ba087c08d1b4e03246d0919f1b1e004c6ce84631b360f241a283af0fde47fc0618a0702ae364c3ca81a7194609a42338d9f0516087c10540c9802636740468da7050a365445c80c91b46004c6ce808d1b4e0a146ca83cd12be06646c683f11b36037466691eb1b4a2024aa68114819303244a480131b3a02346d383cd12be118c0258a0703323634a8688090f9e47ac1d783b10696137c2718d9f1b4a3624087847123b21dba064c0131b3a02346d382851b2a03041e6895f08c61a5450381991b1a055c3208ca3019205f46cd83f11b46543440491eb075e0ec41a584df0fe6367a0bec0131b3a1a5404686410192369c5038157050a36540608ca3079a257c0cc8d8d01ba33348f58da5101211c408ad3e71b3d03260468da7050a4c52009c08d1b4e032404c846908de36846cf80131b2a04541db853300ae366c1bc914f249624e41e98ba0822b03240468da708d236840cc8d8d08ea36942d58c890b960f9462790c71b21004e064827d013202940468da703f207ec6c88d8f00260edc1f640c9811a369c5038009196203246ca81f903f636446c78d97007a06d4015835f05561aa45d840c9811a369c50391d9033236340ab80c125ca4bac6518d9304d6364402f81ab0f3a36640248c4f1b1205741f082b71b4207944af87992ab102360468da9019236741f380dba5ea007402940c9811a36a41078d95037a07cc6d0895f0332363408a8d8902b6011c22a80ff1b460fec9c290e12286366c6c780db23de47ac06480dd10aa364206dc05f1b2607d46c8862923e902361078d950332363408a8d8902fa443c6ce81f31b42036c046417d87ce05f4030823682fb0f9c1078d95022a36241118da502fa22dc6d1422383e636844af8459022a3624023820f1b2a06f40cc8d8d02b60f9c2d5874f044608de29a8d9e844707cc6d090e1229d08561f3862d218e0efa107ca07042a083c6d4421583e636840cc8d8d02ae55140d68d9d1002367a107c8b9196e366c0f98da1033236341f38d9d199a20046d2954d1b3d07ce1fc930a835b11ccaa5411580125552087cd8d02ae057c0ac8da51b1611c4938934681df00fc44a40dd88aa0f1443a40db87f606646c688011b3e11549bc8055236a014c0648d950132366c00e91eb078a202421893ba8193115402a91b500a6025c6cd801b078a0d140f6860d075d023e0cc8d8d08aa11e46d287bb0b561f52009cd9503da06d4007c1fb1b1d002e06492288013009c22f8d9d001e362c004845108c2116c22a8da51b3e36842a6841725c2124c9854009a722002c0778da9002600246d2810f01ba364422f8d9d01b63624023808f0032056c10a40ef803203bc8a28d9481df117c6ce80dd011b00346c8400b822a03746c8845f1b3a036c6c4808f011a06b46d48617001636641359374811b029408a80dd1b2200246d2845f1b3a036c6c480cb011a257ca998da11b2a1854136826701de36a46c987750c2e14920d6c11501ba364406d8d89011e032c13c82731b32364c0b382b72605045606e8d910012369422f8d9d01b636240ab84e31b4606b44af9533021e36846ca80a50b72185413682670b3236a46c9861725b6191408a41ad81b636240d6815b272106b606e8d9108be36740d68d9903e609ac13c8d95001a36a20f9c1f3056a06b4a9a8d9883e7117c6ce80db1b12138c6d180091b4a083c0f98da9002611e49488222835b117c6ce80db1b12138c6d180dd1b22011c04782b7041e07cc6d4801323de47ac06e8d9108be367400c81ac8447036c6c4808f008e47bc3cc80dd1b22007c0f28cb5034a4b246d341f3841e03746c8845f1b3a036c6c48047011e185c0f991ef0f3200340f28d95034a284a0f9c0091b4a003c6c5801f02ae01846cf84710a9a101405340dd8012369406e826f1b2609dc6d4805f011e09a46ca953301b6362402382751b32059c3b78091022a02940ab85a0822b003c6c5845f1b3a14b42a6883f1b3d037608a80dd03e636a206ec00f1b16037c06e8025196244720f9c00f1b16037c22f8d9d01b6009c00c801f004a32c40f581ed1776188c6d38793050a365208ac0091b4a007c0ab8da108d6030c053410f803e055c054895f014e11ac6d04009804a00246c8810f04ea4bdc0048d91021e09d406d8d8902d2117c6ce84e9001e362c04780cb022a1ee402f8d9305fa4ee208ac02503e5043e0048d91004a366408781152a66365413481f383e618340f641159b32117c6ce80cb01b63624087888b0ee200246c8816909d2011c04787b924da364c13780132a59) (ReplayFast.packedGroup 6 0x518a6ccc1891ab9365e86c91d49b2b06249f0488b9116341a6c9cae50d022bb26c8cb8d0d022e525f4ce991f0e03ec7844b8997d22e240c289e29b1f323c9d589f08bff11942ff4d8d86322aea6c5c6c50d961b440e14d89895616342764d538956534c67e492f8d0e24ba42ac6e510a92ec60c78bb09a5302cca864d098dce51a229dc55d0a7533f62af948c974700945d148278bd6209a0ddc5eb037520ce28e88328007058c0014cfb88b64cf2468c45511a13376348916a999b08ec8bd4cc7807a0d4a65bc57f211132d62bf8cdc996311cc95e4caf89be4e9a651c74322ed32862b98cfa98f3016ca2e417582ea46ca16cc6d923d103ae1e280ea854b0a9416c47778d021dda3fdc6870ff531be37893e2879f02c41e74ba380322e8a243c6e7090d06362b4818c98d30c248994c538aea34a2288ca4f0a21313e2ae91fa8a9f153ca1e4c498af6174c3958444986b05dc88a4c2f8a9a44a2610c5790a3e1d0c2e44c178af61a34249838b0889301e92d85f897d3061c0c7899e978f15941b8850b296d2ec66ae925f0f6d2eb618b89ea95d32ba40c14ba18f820aea5cdc58b11092ba63489484955717ac33146ed8dda4b2a51ec58b063a481a277c0ed1479128e25386e10a16158c8b684a310f221dc409881b09f203ec2774aa3812a167a550cfb90e163e2251ec31d052a4d82442c189110928d62f0931b25be18f2509c18f0a1a4cda0e3c1e7038d27ae14a916892fb1b646844967a8e2135a4afc51d24f924e60c28d5c925f15a4a3e43b38db20eca46ec6d5279922de34892c48c3b175c30e48958a0e28d23a9c56b01ca1d4c27c4893830a435c445d25f1ab92216679932527a121f638b84af2946223243acc9b0d2e327242ac5df2531214e0af815d231d2146189806d0ada439c11948418aee048405c483f8bd20872282c1d5179912062408b9b175a141460b4837824252e241ad44119de0c1c13a8177065d2046194902890030b745944677855a1b1438841af880206bc33b47f7a2ea0aea3f9c29525391eee410861c890b115424247b989ea4f922d2c3192956341c55d88830b4a53923dbc5191a0d1ec627f934c8f5713d40f247a9863248e23d1c7a317660db45f2479f87162bfa3ced18b11361f244128be905e51e663cc89550612254a3ccc30f061625f23cbc3130622288a3cac313061a285a3c9cdb91e3d1e0e1b083b88f03025c4b34775885a10ac841477388aa214a3afc45d22551d3e0208152833b024c04d819c8e970dc4603473385321a8e87891ba8cdf34040ea82848c8b075461646379bda10ac7d0462f9f5a10ac6f3462d853e03d2312c36107791866149925a8c2b07542dcc72f18e215166a982b08a7b12dc25a90f88a6731cc80d86d28a5f2f0c55045258b1242fa275c55b0b12479c29e446b8a1633c2231d51108c647c2233c0250032076a22fc03d00a5114618b818519f107f693781fc8863396c303440d86e24dca205c5e10cba558a204c185067a1f842b6872287db061496843bb83a634c21d9c56b01ca3422177d37d05de144c28c8c168763144c617435180d211c48d6434f8b0e2aaa177d37d05de315a198c49303410bbe9be850d18410bb6624858b18d10bae86e8c6c85d3162464442e782da525216ac2a118dd0b4e14f8d3284630c4c345806d0ada08c20dec2a103790a2e1c48f3e850b1a3c304426d8956445a12fc3070602042451e420b8b02082a12dc4f31a8d08de18e829501da141c8fc42358636399a111c6c50d864cfc107c2b106ce4872105c52b09ad079625383710ad213220decd1f0f623864a0141ad871214aa0d5c30f247d069e00c80b88333528c698417d839a52a20abc1d30561045601590c507064cfa087c691030502f6aa1953d1869021605e808481931b6440840918d222f1a047c279237902360588114800f115c05784270a6e04443c2878101221d7c203800700e1004e3968154801f02cc551400d836a43f2005c23505110026064860d001200340058d94801b00240068da9011a369c5038157001e36842368012801f0024064860d001e36740068da9011a369c503815708aa0f340be8277014e11cc0478d9f10120d2c9444009819218340078d9d001a36a40468da7140e002465880970182030c6ca8da108aa0f340878d910c6e07ec6c78d97007a46940da82c300563adc87e834306c6366c1d78d9f23d64352087c08d1b4e026404b8a07196903260468da7140e03246c8810f012e026465a417d9b2202341a7410f801e36740468da701923644309840b0017003c6ce800d1b5202346d38a07033236340ab800b04da06b46d080a71b3e257c22a83cd08f20d2c6d283af0b5647ac404848304f6453a064c00d1b5209dc62991e30036363c026808d2a39003e0468da7001a36a4aa28d95001e043c0468da7001a36a4aa28d950192025c8f19540821f02346d3800d1b5255146ca86392a8103260068da92a8a365423b808d1b4e281c0ab8013814e09dcaa0400d811a369c5038009001a1834308860f1b2236748fa8d93002636844af8459021e363c01e81b523c600ac04b834306aa0d740648d9b1b3e0f0ca7f410f811a369c006860f1b3a18446c8860d021e025c1dd81ec821f02346d3800d0c1a183c6ce80131b4218446c891f51b26281c0cc8d8d02ae03241e183dd07ca))) (q (ReplayFast.packedGroup 6 0x16620c8c3f3140e00f4026809723c650dc37a81b505320f7446386c706b6026498783f12602153c4d64007a39a001c78c8e511dae3c4478b8f131b62431c017813b199d001e2e591cd01960f3c75b80df096e058422e8761032239b47698dbb1e52001c79947619b5e3c0c77e8ecf1d36393a0c8c5ad0322040472a4191866e212c405877d0322392c5df445d9daa3b6476f8edb1dc23b2c12b804b2a36137c22e43cf8b964e5c16e83cf05de3b7a19cc03d07ba0fc41f98113140e013404b91e3286e36f404c91cd086e097437a81b50532231c3638095261e235c8cf83c3071e0a2c8628d4727323adc3b0859905ba0ce41e78ee50e723b821e7c3cf1e0e1ce478143cf866e094219cc94d1e323c7476b8ef71e223c4c7cb815f04b20ce212ed437007a013404b91e30dea0fcc0898a07036a0a641ee88c70d8e00341ad8099012a4c3c46b83f1233e0f3c12e86cd0bc218c41a982af05ba47344d6854f107e08f48ab93d313764e642cc8f9713ce3e5407e8e6a93cf09440c289e49377033c88f85991f2e0bbc12889e5030a3e5212ec3f3007a013404b91e307ba281ca1b82990dea1b1c1e7800d01960ad446b863d0da64c0425980df096e26ec202825d01d2056ca4881691e8d09761f8803d009a101498783dd0786279c736825d1b9d279e1f883f30e264c3c0a68695233e172c66489e7137e144c5a14cc9a33e0fc42e583f30e264c3c0a689d113b60bbc2c3906e93770fc41f99437007a013404b8a070532478c37a83dd0d8e00341e786d301be12dc8cf803d009a473446b930f1bbe05344dd425d81fa09724ddc4050b963e5c4f246c7809a025c36392210c7926be3298c84879f00f40da83dd140e013404b809923c650dc37a8299062a523c1ad89af0a9e003406583f102ce183405482b5261e231c46b919f078610dc4dd83cf01be12dc2028cc91b9e375407d80fd1f4d37560048e5f1d5e001c7594cc982ce3324004805b1bc5332607e8dd51c2a38e46648e409c2b03ec7a28faf000e3ef26f1c167008e09749d0937f1d25097627180ff04b90f3e02382b5140e2eec75b90ef107e0d4c170821f1b42378c02d8e1501f60f3c07f8e929c2b059c0238e1509c603f412ec25d1ce1385602d8fc11f023ebc132842721a9378e00480fb01fa37a26d0c0471b42378c70a8e2b00c20f3a6d0c167008e3ad47bd8e6f1f46095c0178da09d6b016c02383cf01f63a322a7c66d0f5a153c0e193d3083d26ee21b88d707e20f7422c845513764c047d580fb1d6926ee22984551d5e42940808fa2935f50dc01e804d01320c54a47809723c60fcc50383dd07e2231c987922b135b1bd4a6b93970c7a00341a986cd24a2135c1258691019d0ce60258061220e0d2c0308f071b5e183c19c42d9935a26ec4d791f705b13a6e09980069caf0c6c1888866929b115422c8453214d10de1f8919f11ae25346de8e5701f610da72bcf2d02023b726ded437226646224a6c8d7233e39cc4a68e5322663a6a4a6c0ff1d75196607f8e72887300f4764443781fa3ed2128cb8d0ca62e62089d19f1b7a044c798919f226641b2089cdbd07e2044c13b91a511ae46248998e571e6a04047714113807a06d408988c7086e0f0c1ee8dbd1e4a4ea412883dd29ae0aba128d3a90c1a06d40f58251234e115402588d722663b8c7958f1b00c2253432c4437836a00f41ab93011f5251040f580a51e720d4c20c8439086e092a79cc3571e713ea60da803d0227044c7644f3987161062792cf25226641a2782c45909113b26a0b81ec9b7b36f41f888d71cee03f47df4dbd87e23ce2089c6f507e20f7401e93971b7a18f41a9872f0d221b342f381129b7b44dc1ee83f11d921bd431e85e70d8e1b348cf81b5007a0a641a983c303d20ad446b9189118e013498791cd2266024c04c824b25fa4e3c9dc812501960b8420f8dbd1f323ea47df8ee31f66059c271825c9b7b3ce47988f251e363c146de84590096016c1e74f3981f603fc7624ec99d92235c8c48fc7226603ec79c5137a72e0f749495133859a50da895cfc71f52185c7b84f3d8ba605cc2e44ed1966a4d045c64aa3990a162c62d416381322a8a0b0c16302c2056c0b38f3c82c73b440ac81631dad3b467688ecaa253502464542d78cd646dc16b4d9d9b3a26e42b38c02a23b1b5492a51178cba4e5a887c473083143fe25b80e090c7017443150dba19e436ca0e50e7885a43522d3d0e71f72169ca9d50e78b5254ea4e4c9c90ad615a44dd50d588b24fd2864c3292a323562703c37d18a5346e02f805b1c0d33ee67d92e9271905060a085671a35431e26f84e11e21302e0bc8471233a009c9694a798d8a1b3c31f4a47948e302c3458a78948f1a243438a46a17f1a243438a448fef1e0c32340ada9261b3405644998fee0cf217ac20105e90bce3e4882505e61aec24c50898a163602841c01728ed3e8632e8f409f130c646f64f1f987e1a0c5f24f098b1236323cec5890f3938b618b829527ae03ec8fc4ded867a36a692f924684d307b48fa8269048d369e2e6816f018d1e7608585610f39368e18d917e8e6f368c39b445d80ba14dc22e89fe9b4b04e40014da386320c744b74da1884e114c08640c7818e065c2e64d9f8ace5152634c0e112051ad618c8769240e483c35a8c689b3b15942b689e4851f0a3c1234d9b862e) (q (ReplayFast.packedGroup 6 0x51fc7384191829a11f46ef8191137100be0a680e902c200bc1308ddf1c3a475c4dc4261808e0984030845301f64dfc6ee42619bca0cdc70b402f808e00bc07d807304c23e42039c453084e120c930807284c33df47d18cbf04ae21aa0b3c03d036a001c089825d11ae473407582ab00061bdc1f288c7286e4c3c0268093012a0d4c19c80a9013207a437a86d50c1a0f0c1b182610c6220fc22d939f162e14cc655812b0b0a14b4231862302ce2aea311c05f00b601847044167929a18bc07d8167008e3774311937e8c5f059c4a6804701f6188c9bf8f7b1efa3e149a18f788c47168c2934463929a011c004805b0c5e059c31184630b460ccc19b945724fd18be74f8ea91d3a4d0c7504623808e059c9bf84639d2e3a3474a8e8b04ca118a130c43704c103362e7803d03fa000c23e80eb04ba47340898007036a0ff422e8623019a034c7314623800e03ac001847d07fa00f40da825d11ae0aac8e683b7076a406c3548623220a117492c83a90c1a044c1e18c9f01d2058465c862f1f2a03ec752462f8c7639b4335862f0ec119ae0748ba88c7702bc0598de88c5f01841328459008e49048f78739258e1e9c3b88d8d0dba0c6c34f92d91aa62612311ca070409173e12e91cd11ae00f40da800701d6000c23e84f307fa117464f85ce88bb0edc032845c8b9f09740da800701d60aac001847d09e60ff401e91cd076e0ed480d86a90a760d4c65c85cf09ba431439780672409173e279854b21a114ee37b800308fa097400380eb0556235c94994ed03aa19fc393872f0076055429d83fd09ba152c1da86a90c460bbc2e74623a45a14f22e7d4570972037c7368799295514ee01e83e5286e01340f4921f222d07f6001847d04ba001c07582ab11ae00f4311862b0a9613cc1f288c7286e013498786f50126330436381fd198e19ac94994ed21de14f422d872b0b9e16145b58b9517022d6c4d080e5080214ea0fec6230a9607240ee81d503f90636072818c83fb13cc37b825103fa1bfa2a5c00308fa09740da800701d60aac8e688d7007a0ff42e591030d52152c31d872f0afa15ec9498cb906a64974317463b800e03ac001847d07fa18cc31d81b504ba0aac8e688d7007a174c0a7925d0e564a4c1a9862f00c632e421b9141189118be125826f0f5918ae28e86298af21372311c00304ba06d400380eb0556473446b803d277250dc37a88c7009a4c3c04980950132116c0aa85330c46406c1da86c68c4706d423e86230dee1aa429383fc8c471bdc10285390a4e29ac73689a08a67431426d445b800e1cbc9289293198d043618e8b02806f40ec2719034800700f402680c30152026404a809304ba06d400380eb286e0b7437a930f118e0aac8e688d7022614cc1f286c70006149c8628eb70c45000e37a80e9008e06d466086230c623adc21b8539274a05843148f9d1ce6379c7c98fa51efe3d0c01b81390006095c7ba93c10cd618bc7d6821f08b60432314c0fb1d223a8c7308009066e04d44d04623808e0f0c311815b01f63a4475f8ead1d463ac4760800904ae016c2314623808e3ee47ce8de71f763e4c7d28f7f00b609640b384628a670ff431983b5086e14cc2d090c5101503ae12e91cd11ae044c003803d036a0fe410a83fb0c56197c32e86230c520d4c10f82ab118e01349878093012a02640548339086e1b4c86285a101d6202e2e582ef1d761e4e07d8fb481d716842e582ef0f261d8412c880b01f63e9c7cf80eb1bd1202e75287391d851e4e7c0877d81f63a4a3b0cfc101f63b1a2ccd08d1eb6430482690a11c82017413290e68a9f138c270904684c309848cd447f88fe13a4270907a88ff41f4271908c886f1c5c3698205896e12d4015419180123a8c2168e9c822736f4a1b8bdf022650dc12e82c3239a00f4026809723c61bd4061809901264c3c4638007036a0814084845d07fa1b1c1b18379032210dc28e90c509b615cc6018c1317e229045fd4437a61e00f402688c7286e024c04b809923c609748e682c30226081437a81b508ba1b1c21b8363836a1bd41b1854f083253b41a9869104950d8e1b190f088bb0ed480d83ce886f081412e8113239a00f4026809723c6030c049930f11ae001c0da8011079e0ff40c883790a4e33045f28b5b137203940c28e4c879f0ed423f802a86871bd41fe863d222e149c41f8353198249446554205807a0134876803d009a024c04b91e3286e097416183af11ae044c8e686f50186026404a8007036a08141a143af8d9a31a21a1c3fd0c660ed4015853321fe43141d790df0b95044ea1b825d0586473401e804d012e478c37a80c30152026404a8093261e231c46b8007078606d48a182150cba188c3148353043e044c19c86d3218a0f3c395872f0ba6167c1a143cf8f5a092a1d7c59906870bbc79b8f330e723c5a19cc72724ae092a089c6f50226098601380df0a65044e306802b233a0d0c87884b509620d8c09481311982064417781131b7506466dc8793032236da12ed189286d06462168f26822701d41778f2d129a1d743b191eb0f9e0ebc2418f230b5a3b62067c6910661001ea1b8299055e0fcc0898a07007a013404b91e31b7a10dc12e94370dea0a641ee88c70d8e00340548099012a4c3c46b83f1233e0f0c8e683390322001c06782611d6d033e9cb89ad06a6033c11e911f26b2) (ReplayFast.packedGroup 6 0x18f418183010d9a047410b83bb0e6537465c690d711061f8443b90d90a0e281c6e89211062a2aec733858513ce29da6e8c717171a281c59a8ed1063216147338b6714ee0a646e882b0851b43642c6828d05423b423dbc2a10f6e0c0a3d8c7b119091ede67a82da8f631edc62d8dd50f622cd443b90d90f522e326eac2a11baa0c0c18a8a309bab04240908a4118e937460e981cd1b791ede64289e90ace2e3418881891ba230e428c86f70e8a52ac3db867f11024cec4078d4b18e937460c480e50a321edc08388809b7b08143994dbb871233f269cc57f071234e26c3c58b09fe3102578c3111bc1111e2c184468d5b2d3c1308ab10d5a491c44187e1135627fe0c293d08d5b2f3c57888871b0e1ab44ff4d8784c22d3c5588bc5248e21dc86c8cf30b1a2ef25d4c74515d127fe179851103750bce090829b0a92279c0bf8d5882170c3418e920d0b12042c179889a8f3b0c343ce488b862648fa37ec57b0ba51a6e5d4939883171b8c28982371b0e436c4458e2d02be119434d818b0dfa27fa6dcc0830b060542578caf117b136d607693609b57162499a4da181da16348b04d8d9752135a6adc74521e931a6634808319552bc65588b07046e2ef254dc32904c219a416f9060950b2a1454d8a85063a2bc26a9d4590a6528e63448a389a9f01148624d1fa2b21aec8b44d138e5e093a5e0d4bb178133f626d863b096612c4667c1d3039a00aa664c45d055d331ea2c90fc997f02640518196995716046a384d7096627264e4815298d316046a384d709ba12cc25883a118d2010c4e4452b8a560ff208ac5810106054c08e9217077634c40e68114993f07348624bd18b021e9c1fe9399008a4aea5dccbd10a0e2ee264ac317031e4bfc4f54c69aae20e82624c2030f8d30ee5db950e952b092454a824c980733d4a094bc79f36504a5dfc289205d1fde36686d10fed2ede0bb952897531b4457141298252119c6984b97862228660c2834088130c44204498f8d022f524abc957131e0c4c50c4b8f916e209a2b7c1c92695111e0418d85230217448ee8152809f0a546cd831723f2111c19e80d3026e0444027856e8d67353c359953696db0a643c145bb8ad20dc42dd86b10d6649d49b94b5f925e4efa156c29305592d0e348808304992cfe371911c966f020c0a94b1f831e219a528d1d30495022e04580411a61152e2a58d4693cf0eec4f341e5881a50640f249e7a77a347c10982049393456c0aa49bb85fa04aa4d6c0c52791261664a80f2929b36d46d54375868a0dd2435c1d50d1e4a3a425c6872461202e25387f28c7718ec15847fb85621b4499f47a785621b4426b47618ec20ac23b8c4fb26611d8636893988d8f15cc69c46b5a2a6147c36193988d530a6c6ac466b8a5a105a31dc6d109b514c630885308c6f425480885318c26420200ac531002911fe23f8f188c67020c348824e8c631a3c5d7462f86361ee22e7c4e91e0116ee3438bc68b331a1c2eb912e8a9716ec99145498536293229dd279267d145e2bc85c889131a045db447188fe3c5a231c30b061a25aa22ec6cf0d8a1b2c36886430a2e535a22dc0451965114e1c594cc887319841c785210e1a1cac3968d5a87fb160426e43cf8d821b0c2908d1286c715ac07284f886870d0c09c81351ce50d0e00481331bcd0ce603293ce85d7163467e426184c209be3298657179d0986a3c8bd884bb3f0c2d690ba8323000c22f418d87922d7a0b3d0a3215e0f1485b4113885a00cc1e2834501ba532c1bb40eb80b601846e840e98a9211c4785402f821627ea003c58d05d5000e0da843904ba06d400380eb118e000c23e82ab239a235c3068113078600f40e4802f05c21c64a918cef060609bca208109079e0ad437a82dd07fa013498784f3012a0264054836306f2059c9cb863d129a0d4c2ea85e7043e4f4c074939f0dba45b443c8847104a063428e8a511546324c62d8c7519fa30220c6d39f0a4e168c2448809100e47ac3ad818d0bee32b406e8da11c3d06366498c751872554460440e9a8824e5c1a986f50c7a179c9e985a101d1059e37a86311d6e10dc86285391982149a074c47d06f20ff427994410dea06d40e493970c7a0d4c2f3915727a603a43158c131886325c64e818d13e1058631b8fb281d311f41bc85b5182611f46c78fb11bd500bea1b86f503d203ac01e804d02c2026401786a50c7903361408a80805f097400380eb11ae044c07491cd261e0b74001847d02c20ff437a81e9007a013404988c70d8e059c2938cc10132025401782ab0392178431883af107e0d4c08483630686092c06685850cfe27244f8819116da2c145ae8b8f172e0c343fd419183fa0c4435a819083fb1b5c36c8c3a83232c4458f8b370ff62cfa0b3c25d036a001c46382ab007a431429986d3107e116a0b0c03d022603a412e91cd036a001c0268099012a024c98782dd0dea231c01780030556235c02383c324b20f9431983b508ba152c21b901b00562eec0b085a109660bbc2da8598805f00bc01e853b06a6033634888c7261e4ee4125402f807a14ec1a9821f03fa1bdc001825d036a001c07582ab239a235c306811301d20f0c2e780cd07ca231ca1b804d261e1bd4049809901520ce40b383af02c210dc3698f0b218a149c2d1802f001206441308e8b1d1e00cc039426180b60cdc12b8e6f1cee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc1468a070c921bdc47995370ad219441c594cd0f3e178c75746518ca23032083c107149609bc1c78eb503a2076450390c51db20a347698ec909e623cca9b4ed98ab2136a769c38f09b1292e08388f304de1b7452589c71da6144ca768a792a6d292e36e810711e6292c9f68b3a9497041c479826f29da3b5c53c94aa91e709bc3248ed911e6292c0ea879e9db353b4a4c94da820f31dc0838ee31db209bc36a8ee521ae21e4a5a89d71dfb194c6044ee58ca6316a771ced1135e146487b88810ca6203c770caa32321094607a84b32731041e36e86f704a231dc76f851322da22040728185020d3b7e3298c389db725e44f7896913424d3c4c5440b83b2102a76cc6531925275e28e828a8d67275c2b686b29daf141c2898c1e98ef194c4f442d9a3ee0b642b6856117b92f8e2ad89b2937b26f44e28569136d26f62b5856d17c50b6639091f7137a0b6253ccc7714f13b4e32889ec9d870a347614ed1851a194c5724ecf8a0e2b32765cecb138e159c6194ecb8ac615ac4f24ec98dc21b8c5664ec38ca22baa027cadd1716013c5984a7997ca15b44e340058da21b140028a789cbf33bc990832e98cf50b46334c25a74a33bc08c93c3014d048e091855697c3522c5f0855f184931066208e5e9cc72e142b18b6485db0ba41764b6d8952484a513ce6316da266a4ceca2712ca0c3c4ce4a2786220c4c5134ead8a760abc55ac39106fe31ca251c4a315ed195e32b85670ada2ad24f1c4a313290a7614e82b092eb557486949718d6e17da32bc9710aca25d2300d4d913c509be1378eac810f021c124426f851a1bdc324865704de5264356426f8cae09bc14686f7140e1ab430085811d862c2c7574ec3940e1924638924a92af160458587a72a5e135a300c64904de195c14686f70d5a18044ab8ccb974a15b44d549578cae255c66586e31a1a54dc32b8ec18a0e2ef2665c65719953ac65fb89b90abe276a5fbc56d0ac22fea300c5e10c01275e4eb855f13692db61898a248d6715845fb426f8c9209bca4c86b30cae2eca359c26f0bc2195c3598513169e34341468b6d156228dc5d28569228d2db637b828d140e19245b68eaf85be452a359c65704de0a34324924b1e821a34aa783671a1a144c75786b30ad215746078a4515722d6c5fd8c1b1d622c3a359c6b31a623a82758c121053652e2757c82f18ee1aca750cea106120c3c50a4ea194520c2c5814e8d94020c2c54b4e718306322c5c58add14e2306c5984d0d97aa1a1451b4ccb851a2ac263bc56b0ad226e2620c309061e284260dc20305e12e4e481863e8bfb17f473842d599ea0b5416d4b6d870a533259dc6511879292e3288eae946b01040aa48f38ca232643418c0c8c030e54a6644698e5631021d8c2a12a110d8e1b18c330aca2f921b1c5632ac10a3614683b106c63a84a7b8eac86c70a3423483630cfe1a343478651187a317c53d8c0d11e60c3c5c8436388d23ab414c828d140e192436e8651187a317c60d916d10f2220c40987e106c627b4a328c7703aa074453d8e8d004e2e441408e6724ce0c548ab8b3a88d30a641d8828d0dee192452587270e561cbc2348ccb05621804001c5e1000511a632486f50a522db423485c908ea28d2525c28d1d6219247a081d903a2178430186f529da0a64503843706ce526436e8a4b17ca307c52a8c2b0d16141c2c690d70956157ca9b830b17262c72525c6dd1496144c686936909923afe2b48bfa9d631bd414686491e82074414c8a070bc2076421b860306ce195c5d98bc5177a157494d4e15862a399a665c5e10dea4c6c31f83b719950ec614686d5140e3a8475683b1071e3ad40ea81d103b21b748628651191232644288a7b0d0a45b443c849d267e27b21d8cea1051a0ec470a8ea11d623afc1b38651187a4a6c62f4bc98d1e2f2275fceb505193ade417876a9d6b19242184eb3814a0f0270ac1d50ca2322453d86dd17220a041878e149d63194461e856319113abe64c868514f5127e04b80a5093d3ab632b865117a53a8674d828d0c923a841c9804d07ba025c04c94d099971bd494b8ccb130a5322750c28d0bc21bd43248607007a01340c890ed0c7d000e00186069d371bdc747c45f17992db637a8b6d272e07a498d446988d211b49cb41e983d21a92746ca070c924a9468086029d170f740c8931a9ce706144f04e7189a61b4a438c17710e1021e043824a9cdf141c2898c189cc70c3c18889629837144c2838c1a9cbf28941858afc9a4b0c546924dd18d0e4b323ccc7991ba20c341898a049cab00a400e81da9c9b47d48f1824898cf52cc63343b18ca20ec21f4c4d707d2136a4dec55f1379392e0c189c89c8353cc26d85730b2d327e0ab8c9e9c5b1c5c25786d29c3b0e4426c4e15831e49da6f5c3112969379e1918de69bd30a8409183250605379e19280a69bc733d49d242c985320b241574dd58d9a135a6e8c3110f3136569718418964f15742b18b2698831cbc2e94abb86223652146c6530519128e2c584a290a314642838c548f631a2c428428d851a316c3d886f704c227a45c68893166a0a843a98c3921ae2aec63a856104d92aee28e8d468e670a0493343b3894e0eca017c561005d0a3637b947b18b61b8437a8a070c92141c86b887721b2206c6e88c750b1a0a346c48abb18823b440f481e707520c5434a87190542) (ReplayFast.packedGroup 6 0x1be443c88471a460d9c9a581c90d0200e444187e110ee1ef43e486f705be062c89a90cd167e0d240e581370d2251446dd898a826f04dc50a434986ce1b1c758418b8af223fc0e58cfd145100e601c84a50976013c2d181070dc61be443c88590dee178c61c8945069229740c58b3486931bdc16f8b5e80731bdc67040158dc61be443c88471a461b542ec929d06924d2c01c885919ce21dc3de84bf163a2eb400a44bb894a2e32128c6f705be2dcc12880ed0cd24ffc78644a5820e1b8c37c8879108e4d2c0e486f705be0aca244c4a524a5013e37b810705be12240cd8831009e277c7c68f8b07f619a2027c6f705be1b8c37c8879108e1a049a581c9226a013c8668ecb167d013e37b82df0dc61be443c88472696072489a868109761b8c37c88830fc221e43e490cd167e282c027898a90632e3437b810705be122437186f910f2211c340934b039244d44184a11849a508c12748319716433460d89a089131bdc0838ce116de1b8c37c8879108e20c40c18a11269607241b78293091120c637b810719c22dbc37186f9143e354434880831102203c61c8c851062063c50984a91846161463a890b1669354637b82df273a0d8c6af8b5f861242c459a4a1f8dee041c37186f910f2216442386812696287c0e48ab306c6357c1848ebf16be2c3a670c2df056632dc22f4b6f8dee0b7c5b78bb788be0aca5b7c1070dee0b7c3718cb7176e35fc6708e6316dd3386371890114512ede5c686f705be32dc37186f910f2216450f8b6b16be2d6a5a9c05525ae338242ac1e310a92cbe08e8bb721910fb618883ec95c7469ca208cee9423041c37186f911061f840c18ae316a628446888b2e957b46047e7809088b70acc22d853a9417433c44187e110ee1ef43718317257207d419d4489a19e21dc3de86e3157a1a042448b3f097e072c5054c1b8ace357a3e2c685145111ae0c186e3020e39c4664846b0d0a1f1450a4be3820e28a4738868508d52dbe0838ae322390afe184830f1411081e50d830b15e5005686788770f7a21e43e486e30daa0a546a882f1040e1fcc15f80d500292d4e60d831725aa29b250fc681157a1764a56899583920d9c325496d81ee3e6ca084895a7fe2252445c311061225b23e2c31725a91276a378a1f132a2dcc502849d111652d45b8856116a614743e28b6e93632f8c4d84d2f862250aa64ac9a1031e2792337d2af0cde0a1436781568c8b480c34791850c160e6c32249df93be0614a198b8486bf0ef41af84d48d5b1bdc35649e786123252485d28b13cd152e2a5890a8b77142c2dd4b8f8b062e3a05ac0b51e0933fe3738d888b8315c42e048d38166234a405c80b149749345254cb7a49a3ab24abd24d12ad26ee0bb89ba98e315dc69747a78b021e9a1e7c661079d2e8e0138ba281d7017407541fd8daa07f2635c4b1196d20c62b18cfe8e971a1c3a5445186121142292c55b0a4911ae2b1846a82cb059441841af8d0606ba007c15f001d170639585c095eb548c63548d388aa234a30ad2030c2919be901866e9517548c9e94a0da2960aca325cb430c9617424efc99b031e277a4aec95d0a0e281650f83131329202e9268c7089132a2c37c88770f7a21e474687990daa52b455e85d906ce07243fd8a0d10160c2c57a848915ed202e36a8a0b143e202c5024a0d8f322a2ca568367157a07243fd85d90df221dc3de88791d1a1b54187830914162834244c4a7257e12224aec30f0622141c4ae4eb59d6a26441898a1a9d6b0c3c188895895171b84371951306122a2a580ceb516020c344cf4ebf963a0c245b547f78d861fda75ac31106122622198c37d06612ffea638bfe9d5f33dc0a7404f8ace15842b6804e897f1b542ec91a1097e1d226ddc31b07d9366e5568a9706320fb268fcadd0ac62b0a664cb6b158630fc52a8c1b1639300692687fb156a0ac258ac1c9295e17e2589c6d1196e50a46394a1d89e6174c1774a0b943a282c5d68a4895932c4c2ad8b148caf041c1b383891592195ca5286e323421806a6c86010ada3002643c39118ef4314a794c41820e2372564c6d50eca447440c86b10dc21b8c2f88ac8826f306c6cd8317284e04dc4f5895c90d729541858b1c846f1cbc0e88532820f08dc14686490dee0b7c4358107051a09be37b82df21623a8211bc6f7051a51ec76882370dba09bc324869b05be3b7c289916d10ee206c77280ed26a60ea466442518a3a094444a4237846e3b425f8c9ef062629f24d7c9c70626295211bc653135e43dc43b881b1dca55bc440880f0f7a14645038c75046e2cd47708c77030615244f383150b0a347a59dc1831d4113e65b984f916c92b8e0c18c4091e7277c1888b84838b14640e248518a0e2f6a17bc29505ed19462ae8ebe820f0a34764810689e331542b28bf0820f2b8c08384f10b0209bc5038651273e36ec6bf465184de13c44798ae310a23b944d79537190e156c77e83890d8e1942571ca07020e13c4137838f14971feca98933e91e713c4137828d0dee1a6a3cfc89516ed1a6e28e869a8bc7252c673894689e3178c76f8ee50a263b44867887710361b8c37b947b051a192425380ed09e20ea422e8ae28ca3194c63a45e3851a1b7413785e329da192447994991dae45b4a9b88830fc219442b48ac316d608d452a46519572291411a8b5a8bc72cec76186e30a26)) (q (ReplayFast.packedGroup 6 0x287e1e883c7215528363438c1294172a7c18c831b151127fe847903b03f2402a4fec3c520ed0f261e683c920e527563a187108ce742148118673212127362b38bf493831b5ca1f485195020c4c4f845138a2621424dfc6d70db230e24d2c3b50322190a4cac3711885261e3448c969307141c28c8bea93031b2c4bac45f0561070e0e1824692db3dc407d8e828f7b0acc0e98d148f2b1ca438b87270022523c3de446388c61e544c6495d9a6607543678604911f413c7ae9027211e3b146d28e42873b24bc1ce9083111e1e9c6a784d6925f16042c1839c922b0c4c46e48ff863a0a546d048f3a8162f52462c8c50c22184c83548c59fee183c8014895a42a378a445c23b060d20c62b885a08f7b113c20d47a5844225a23cfc887053610da3bcc6cd0d8625d2299c1d103b214ca3b0c2b10da21362003d0dd000e315211bc38f0cba102c934823724951bfe6158561138d194632889fc8dc715942af856d13a9195e2838bec898f131c5aa8561132118562b0855f136517fe38e945b29020ffc61b41ad9a8e06b436345458c664a9c8c08091036e019c02283572796455c5b3942089ff1b8427f8cf08a77019c03192048a53019c031824c8a0b075434882b10a0a1b3c954450583aa480c1588c2d0d9e3552281d36906ce151227cc5d9234226549a544c78ada157c4cb42d98e3a0b62252d157165e00aa24ec1cd185912262ec85f121e61d2222dc5d9238d0e6e30a920303aa19bc6998b0b073631ca1c2c54d02f2474215ec62b190e07343b04285a54a0a120efc4af1a324dc200ac01503be0af42838aca857b0054289850703be1b8c08386f716ea307437d88830fc20af44ff89ce857b13cc15e41df802a3b3c0ef838485e30e5479f41ff89e6255a0efc0150a0e146c5de801505e2141c28c81df08b6041c0ff94f70dc613cc0838a5919be2c8c1878685071e060c88e8cc513961584622445b802a141c5bb41df802a146c2838c5b0d5a1bdc22d86e3020e077a22dc6f7002a13cc15e86e3020e116c37d88790a32141c178801509e6296466f81c51396257434281ab0ac2195c6628c4488b7005428d850705e21b8c27981070dee1b5437d8879057a12745a342f185e2075424480150a26116c37181070dee1bec43c84a503fe2acc37186fb11061f844ff8980894b005437b86d51326140c25294b516a20e2c16f931c894b075425242f1820e005426381ff0dc61bec44187e10912144c22d89ff020e1bdc4e082f11301131e2448ad3002912965598d7c8913122400a84f3094a07543b044a58dc6041c25286fb11061f844ff84c683bf1a042ec81df21d60a4c48a44c78dc6041c252801503fe141c22d81070dee27344c182f18d020bc2252c0150a36141c252846b168d129600a851b0d5a122400a85070dc6041c5b9868103be0a5408386f715ee0bc45b94489802a1464289845b09122d8c2898519137e0c440c28107063633e2244c0150a32146c283845b0dc613cc08386d5091207fc37d8879094a07549aa846b173e37ac4d244a58dc61bec44187e1094a27fc4d244a58dc6129437d88790daa272ca5a828b17d5129637b871f062223cc17889868913005428c850716e111ae0ea838f0cdd116e37b801509e60af41c2ced700290bc62ec8d6d21d50af62c08d8c83ff1b8c37d88770f7a0c2414a8317057a03fc67c41df8df621e436a85d923424a741b38488802b005457681070dc61be444187e1002a07fc0ef831b1cce29f20efc0150dee0b7c0ff821f2162041c37186f910ee1ef486c8b3d25720bc45c18cf321b6077c2ff42f78d1a0e1462942ad8072116a0ffcb95002b0ab400a86f7020e0bdc37f887f0f4a280414081fe88a344d41a4ccef03922f5a156c6f70a0a041c17b82ad002a1bdc16f8d93069225e457285d914ce52ec6cd43498e3e0c444458bc112ed0bde00a8aac855b1bdc2828107002a1bdc16f8d93055a2b9437f887910b2211c2ec8a671a4607241b3864b157224bc56142ad856632dc0e980528207061c5114015802a041c37186f911061f8443c87c90dee0b7c15681032162041c76d818508a249ac50a4105927e338c4584103802a0ab441781070dc61be4440877910f21f244d08a290dee0b7c5bb80ed0206041409990b105ee2c0a128c185192907fe0ff804f83922f3200ac107009e0d2415682510afa0a2400a86f705be1294235865d0a5240b444a84bb8502297a235c1070dee0b7c128857d06920ab414484a508d6199a252c96d205e3c3414080ed14bd11ae0278349055a041c2358289002a1bdc16f84a50d0a0a048a3902d205e0fbc81584c71d0d12964628a5f14f6283407681e30052009c0f780f51dd511ae37b82df216233221a4c04f002a1bdc16f810711fe283401386f705be2ddc07a80ed0f3e3c341fd8528855b1bdc282801484a3013c00a825103162cec2354251809e0054371818b16d62cec5f1418b8dee141209bc633135a2d0a027c0150dee0b7c01cc53b249a0e1c5064015807200540278137020e1b8c37c88791026266c5b280e50ad613e2027c0150072013c0838251026f34bc4f44015826e041c01c86f705be062c37186f910f2211c9a581c9226a1a048668b3f055a00520c5c137020e1b8c37c8879108e4d2c0e4868100721bdc16f8b6b134244d42b590cd11b904de02781070dc6) (q (ReplayFast.packedGroup 6 0xac49bb845c824f34c416f81670de20ac4368829f0e02066c987805521c2025c04a80c10ec2070c0938481043239b43d247018e020b7a465c0a51ac5059e0b3801700a51c0602a81f3012a026405f85cb1062513a042c2ab008a073404287090e0a537c6634085925e0e7404294df0e02232a4fec1551ce2054a0b3c1670c17117c21c45b98b0233f2250d12d0142442a21cd30f00aa2d4c69882b1012a02fc2bb8ba682cf43840b343278e8643920b3c45f02cd086e180826b1cbd059e0b3821b0cca34c4653930f00aa4ddc0298097012a02fc00c8327024e10e45428ddf135510e61e48b830e6d059e10d845f02cd088626c84dd0d861cb438641678ec234c433282df0872120402a93770186059c11044398cca1d0c38686c50561086e870821a877f4b8c250422186521a844fe421b88be086c72d86090e5e2d4a10dc2df04361c2c1df421b88be10c42dc81f308720b7c1448d310652182c158829d0d9e4d1410d86090e5e39d47618481261e4ddc11089f3078d3b0ea278ec1817e2a7273ac6a1065223cc54290411fc607d4808460b8e561c1c30545b98b7213721dfc45f21c210c21dec3bf077a026473a49d58de62752756c72d00263a360a98e8b82da501223cc46d0d4d06ce23c81b288c33fdc2308ffe9d0f0a341954e838cb61c3a730c28114ed374e10981c69b9f09344d6824e97072e0c6e783c506870d0c7a183431ba639824ecc6cd13b24312738c16d225938ce3798e329cc7124c346838b244606826c0d15f1b0139768c889f08c6b104c31a47c58f8a2e524e5c1851395314ea3d866316a20a2472e4635896a314c2ba86350aa13976350887520a9374636b8dd09c87323c2b18c429c671d0c9da4b21968618cc1b38267164246026ffcd6916ed33b6676916f186d37ce5c5856316d51076976841c9bd71604ab8933e9ae70e4499f49cd991e159460946e38d2e4b722ccc6d70ad21662042cbfd072e1372020c041010913ae25584ea8c2b1b8c30a466f8dae35ca30ac66f0c2a27325b0d53f16c11a8e15086a29bc7532c1ba4dbd8e2e36f21d1d0ed17250e36061844e854f084c153408181020e340674023802e008c1d191fc84f3029413c83b90c8d37362c1807f27b52d8e2c1807f27b12d865b0855b16c501e624a80789b770e241fe43e38c8e0f8c31f4da5a85e466a6d0c3eb07ea13524e0c6891381367e6ff86171c65366e83f8617201d365e1ff946c9b1b01041584d4ba52a297a4f2cd4b0ab615844f24d4b98da159c4ed4c4fa112313c0998d4a831b0d9c0c64d899af2365c42244cd86e21332439c6d510e535b61b386c69aab01b49514d51851a2372569c56d0d611876327861c936315dc569466f8dc626c20efc57303bd127600d849c838f17a40e346158ab6185221cc1d50cdd0f3e1e78438947b1b5c8e3414186220502095c6e7147904a6094812a85e7221c17943b389f60eca2d2c3090b49353e05992ac90db0fcc74542c9859221b25e8c95717a1169e2c285a68e9715a43a5459f9c32167a697c02718591ac6358911c9a330dc42fc4bbb8e2e3cec2578bba97b7157c5ed4073815e01ca68bc0a52331079e0f382da854715f40a741c78546071a68ad50b19150fbe1f583ef0b91146e28d8ec099f33f5c7f981f5205133c652a8733163933863998a44999347d4ab44c378a0253724e9c6d7192d042e4e98b2502162b3a611c2b10bfa21f260ec46717ae27240208088983729c42b18a5494e74c3c0f98378851f019c0318093013a0a3a4c6c98d14e52fd61888d9e96a303345cc4741861e1d0229cd4b916a214e25f1c29b060e4c840944bd78e9e02e25e1d24d19fa0e441bf8747893a00aa071c0e30e8d17f6405803912ae292c15585fc8ccf30343438c908c8b075423586670c892f06500868b15712ee632e9498875f1b3c1d749c1839627024d1c5191345124624885d297431a1c5f2459986e2166252cc1e32541268e28389ca931b14642838a58808727240219572861b26344d1830d16092bce5798c84973f32743408c9696cb1b645b2451796622e2c6f98adc880b15e4202851690df1b5c4374995932a304a5c1cdcd1cba00225bac0fb1f7d2636188830913190d6e1ad935e92b31a244ac4b738dee146c5dc4405880a2a725afc18f16bd1ac635889c08dff1bfc2b5855d13b5010e021808896e32c3c2b48b1c96df2cc42b18b1c956f345c55b4b5f830a258257dca290d122e32547ca8f15f52d56343868914352d46050821726412d1e18c831b152d2cfe2b48c08881b0dc4a0d840c82f73e6c6ac817b06052cbe2b494889647020c1be80ce961733a472f4a759dae29d2581cea91e3603ec7cc4987930e2a02515cacb14552bce3448a7092cf05bc4b34a9d9e7a065c2e94a87950e0c7418d8af2950f2a1c18c8a9c95ef1a244b443c7a88e0f1c83983cb20e10f1e1e383d120f12b4e94582050aa502264e48089012a466a565c30b061e2c12559c0a5286128ae50b830914552a7ea038c3e94cf1844307900693fb2a144799090879327f41e4907107a641e24fed07f13fa422a50fcb9906122d022faca0d192d0afe713908b085a41da103c2bf040d14be00e802900d210dc20d43d58dd21cf45d0889c879b14bc18e8bc315ed06362eb85f482cf059c1ea8a1f213e0f2c84d416782ce063484e83cd2131) (ReplayFast.packedGroup 6 0x392a04ec4b10d861b341e7865b29e212cc36886c90e1a0884395800d288901be04f809d0136024c36486c300de19343a1851f0e221a943fb82dd250501be926819c80a7075c0e7802a8093153c822402da61e02ac0f680e3034a095407d802d1bde36c416681f51bed00b602480ab03da038c0d2824b07f6014c00c9311012a03cc05580e3009206940f6824b262202541fd80530032095407d8215005a07cc16d80d713520dd47888f1500de10b406e4215842a03cc1de81f506e90956024930f015607b407181a504960fec029802d00324c4404a81f305b609f406b80091cf23a747518229085a32b406e8e9f042a14c407983bc81bb0f1406e424b9ac6099c16681f50791069602481f303da02ac987803d228601346b1809501320b443ca81a50d9a26120d2c04922860b6c26c930f03e600f402680990f2a07b40558d6305a20b1404a80970126117c071827d01ae06040798cf5004a009c0a686d30bf6076c44a81a5107e188412592510e561a442488a1d083219cc5c441a5815600f402680492286358c0f682d1058a4c3c0f980990f2a1b4c2fd80d70cc503763ae87e923d60d1406e83770c1a2aaa024c2db090a41dc9878e270066038c0f680ab030232545818ca7059a422c15f900f009209540d2845f07ca33d483f87731eb1121616d80e3016207b4055930f03f607e43d98191200a0f247408df70276117c1f29007194e181c216889724c212123d9cfcb059a0dd2303cfdd0322402216dc0e303da02ac8da90e107e6358c64a82cd03f20f220d2c1f505b5038e30380e3007e013406087b281c7181c0f680ab117203044638d6300aa013416683c904ce038c0d283f903ee32520d2d08702023a8a071c9a7015607b46b182cd0792099c0d28049005a4c3c0fb8c9507ce038c0048e9f1a063a92071c47d0202389402d842d01c61d7496049a7a0ea040474e48b98c0e1ece81d81011d11181e9878ca7236a1ecc1e183fb07ca181c46381912072384c819903f206a3fc405984550c261e9406e818721661fba3d9c8b900aa014c7448095003203ec0798ef68c0f035c5e642db83f23f820f6c0ab01ae0b7a055d30f0302386c05582db194e46d482d9057085a2fa474c92c10ec61f3c0f6805500a6025498941ed87ca121482c40d783da035c16dd05d02023a6206bc1ed05b64c3c0c0809517d203cc00c80d700a60534291825085b707b49878e1b05b63f5c02a804d007e415c74c810120ba329c98883e520b6418482c83450f650b6e0f6930f118e00f40c8845f009a0f0c06182db0c9233ac0b1905b2052386c7f9905f00b6269a16dc03d009a030c22f81ed261e0b6c64a83e701de417470d905b20ae340c82c42dba28641820f6c1ed05b6117c326865f0de24c3c0c08a6d0c0e1c32536c03d009a117c32f819107ca43b432049a7809209546a742db85ba0b6a1e3c1fb20710b6e0f682db0ec20dd44d3864d00aa014c04b801b03d60f1a4d3c9a70ec20dd416d91b5135217bc0f686492496277c30582b107ca11724d4cf0f01f63a724d3c2db0c9207b4378930f03021c343a186078026094216dc1ed05b6197c3858daf00aa358c06082cd079214c40808a6d03ea3f7a298ce8903ea39e21e4d00b02023a0216dc18116060b743b041ed85b61c2c16e876103da06041588b0306ea4d141e3c1f7077907b616d81ed0c160f940c0870b078e0b743b0930f007a064402683bd02aa2c0c2bb913d25e60f2429882ec87933a9c07d8f18878f4c3c66043bd9d0203ec77642db85ba07b498781811ac63e6c0a641ed830209443a181ed007a117c02685230186172c8c3945f1ac507b6128930f03020f1c3858705194e46d4291805500a60ef404b8095003600641e481ed01e62c0c0d982db0d9e0a8472c86071bbe269c32789a8878f09443a183c70e1a1bcc3b08d62878f09446b181810e8607cc2e59187078d099e7ef81011cf10936397824d049e099c9ca43c7951a036415843759cf203ec77340e38fd241d41e3907b06ea0d1407149e193c239cc0c38b869b5f01540298095003203e46b1cd6301f603fc7524d639ca2040478b4c95a11e04047544251992a061c128486d90da4a4a128c251171534267bb81f91ed5331e3958289250a4b941264a6d8cbe1c2c02a903b017e04047bb46058cb61812351ca6d03122892021c5811a8e14541fe84b30085112e38c88e10d4501a6031806908951dd63ba91d71c45308614686b08bcb1d3c9c9450989ea162c2b184a71a12142444d88a11026203c2f2920a974f1b64a33442f871e292a119c6d70d16211c3d7876b251a10bc1194b839cb61a349ee4a8586520042497c64f0bae187a3d2c42d22120372242c3c509090bee17d910c8ec303d407b8019012a01323a0d04d0a9f153c78184df1df51a9e97192f327de1a9a23fca5505022daa10cc2191df63bfc6d78d031df1110e28084fb1865086607f8218806f00dc77b443d89f60f3213cd0c708fd08667bf8ddd1ef2340c7bd41b393020862042c581299e1bc4383870b0e621e9c28a8dd507fa351c15584b10966011404283a1001a4e4c21e844302aa054c4e48ae919de30840ca827903660ce210cc45f043109061208288843310e40b3c45f05be049c385821902cd049e22f8126897712ec5bb470185021d02240d26b146d049e0b381270433)))) (q (q (ReplayFast.packedGroup 6 0x30c7fd80a90906109c6fa80bb0faa3fba000c00100e702dc6fa404781b6030c3ea8ffa8003030c7fd8fff08ae036c054809900b60004775804702d21f8c3b788050fa2120c210842d084e3fd47fc91050a5a16442708cd31ff90006000800f817e3da2000c05b01863fec7ff845701b6025c0c0815b001e00040608fef05c63fe4039821f045208947e48ce91fd90b8e061853527fa0f941f385cb0ec24004389828d1285056e06d80c31ff602a44028483085a109c7fa8ff907ba14d206dc0c31ff602641e180db1ffa0f441e58ff528e63fda06dc0c31ff602641b180db20020f4c17140db86c60f0c06d83630132400c0ad82e399a63fd20adc15b1ffe030c7fd84590152030405b80bf1fde37d47b4842d05c616ac1ec415b81863fec22c8363078602a404c8095276e14d47fa8ff9077201842118027003a44ec06080b701e63da47f78df51dd60b8c12c804702b61d621b1c3c301863fec7fb83c521c23fd2171c03122863f2216dcf4919ea3baa16bc42102cb4b0473f40d585e6484448583150b0a059205ecdf305b602f406a820305ae0a043e342d79a3e2adc16b82db817a3b2c10f82da85af37cc06a80bd05023b2c1b1821f03061c5c144820305ae1d149ae8e4314a60b8a16bc6f305320b7416b901c872f1f8439943758e66520c9d742db83062dba06acc3f0ac6322a05ec36301aa306c3488ecb017a035460d839705b60dd45b043978d223b2c18bc7191ab50b6e06a8c1b062e0b6c1bac7170d22356c765431781aa306c3908ecb062e0bd69238f89063221e444181810f921f846dc833b04fa042417a92a6862f3b2c0838fd30d2202f605e87171ab5059614692fa81ab306c55b83630a0a0b8c1de8ecb06c6156491683a105e637cc5b780d50ac6279c60f40d5877a37cc76583630ab248b41d082f316de0c5c14a8083224614b4098871d0e361c8461986e91916176406a88450fae0e5c9338d5d0c92193c13e818119124a9c3198a350de2240c9dc837481ab436490787490e7a1cfc28b80d5094e1a640b243bd9d960d8c2ac922d1a3e0e8604191230e2e1bcc400829905ba073487e87bd082617421cbc5f30be2072459043758c7e190c23b92bc85c730e42b18c8485b72c9c56442d1a1f23522166c7192802467215fc3bb05360474113888b1a5d0aee6a094c28507309c048427f8dd20c746d542798b0e156c3b6927f101a060440e427786321c02133c50109d5086e14d821a84ab09e4238412d8a9a4f52070c6cd0d9e0382044c0890259085e2968596833b151c2cb40518e324b5c0288099018646a43ca4199833a2f640838199169d07b6100867c833306745ec924710ee436443c8859033207b46a4819d17b2062c18a8319160e0c6c55882a1060206dc38c8bd5042e34343369509014a09cc5e987f721dd07b60cc819d17b2491c44187e1033a2f64733818b146d06660f6819d17b2491c44187e110ee436443c8847033226ac487890d179e1ab412a8b0724ce3e249a0831904fe0a0c0af8e8708ca1dbc3e982670d3e4d2c0e4843884cf18344794255833a2f645e781ed0dba09dc46e8255146e24045ea4255833a2f640cc89ab0d5a0a645e7924710f2211c36e8267062a293412a4267833a2f640cc89ab179e491c43c88470dba4bec2c2890b04ab2f545e291a1269615741b381c90ff62eca0f6c255033a2f649238879033226ac38f872103da0c3c5838a370e32062c5e782671766293c69d83670f46460487280830b8e004a133c29b033226ac0ce8bd90a962ef41368bc484ab06745ec924710f2211c0cc89ab17961d1412a871f03da0c3c5838a3705362ba40c58ba5179e16ec5d9820f0a5509560ce8bd9248e21e412a8bcb11061f840ce8bd90316063c2404255833a1d145e58bd9033226ac5e78dd1174a2e3c5d88b06833306745ec8b4f062206645e5856704aa099c46e4255969e06645e58189033a2f64188828d15622214a12858909e62aa46a38bc4833306745ec810704aa06745ec8b4f062204c492388dd110615642b5856119961f845d98bc5177a146c449818507da2c1c2408315116e06642e08a8a84ab0954133c26704ef263c5e74267833a2f645a7924711061f840c58185090109560ce810717b1092e5ef81b32161085638886f10cc907b61848b4e83cf147c5e841d78956163459c41a58de23a0a0cec0d7176d049e37482bb176a45e2071d32d0f51037634b86811b11035e16e81b2813b0c743764085854233243db406f8b8a237a022ce611719003603784af0d921b0c006865f008a066c3c08cbf0af21d0c28f87110c5202141719101092e0e5c6d38171218a049c36886c303cd021628f8743095e1012022c00d0b0201149c384dc808b003432f809d00de1b44269804511960a244d691bf060231a2022c4d3001a197c04e806f0962011486283a1010a1604006809d096612bc06b80dc810b197c36481b7254e021465940dd826e392a06bc65f0d921b0c3a180850e21011626980450f4d02ae1408a68801b01bc25884b30da21b3436486c322a64b8c0cd858101561c34110872b1956054c08c819f225a025c352818318de003412740ab8d86454c97184b10da21b34364852129e21e0c31e82770d86454c971819b0b02054c8768338813b01bc25984af0d86196c8a9809d09a613440cd93510d1e) (ReplayFast.packedGroup 6 0x15e40e881d909ae34ac48490c488730dec2838c5a86f707fc12dc50718c507fe2ec8681002a0a648b841119dae096c21c837b03fe157c08884f308b2141c5f78b4507f910e621c8459022220cc28d437b822213cc21c845906f620cc4ab8b7286f70444279845912ae07fc2af865683ff07fc27981070dba1bec43c884710ee04442ac86d508b60dec30c934a88b7141c62541ff822211640ff8507188d044653f855f0a26044421c86f71cde144409cc68d071604e2088c891020e044426189f6822304442838bdb182904462ec84590e3a041c22d8c1f0dc21bec08890eb10f20d9c0e488590c95116e22d8a531491116e08386e10df621e442394bd14a91166283845913a2158462644598a0e13cc6a3845793a215ac60f4439887227942798d47017910e605e84f31a8e337c05e851909e6141c622855f1b76260a216c2dd278a06ca131cb8d16ee2ab45c8864f14b1003e9fd8187001d034e13180d2884f0a04538442394e20a045c5421984323e043be8f00882310442118f6703f63dc2211c1f703ea3e12208cf611ebe07e47b2410396be040c4aa440d8dae2d92143c5011459052e397814a827f49342dc4065861e1a243d7813f2479018e032806700c6521c143888e880f1bc48c944058cc225721fdc579190e13721f0c687108e0dc460343d983aa2002099c68502650f4e36180d70e210f461e7851f0e8615e4926811300861a4c962420f980232dc1fe82ab041d0f2ea328d0080730f3c01c43c98e56373c00940e3831e038a1acc6d706b10afe2af8b6c818b1ba40624031878a00c200fc01f057d0b3638b82cc877b21b47d043b98ad213321d4c0ef14e503d62c08bc281b3036407a43a18aba2caa1c6c5e10c090bee010849c82ef05dc17d437b8d0212221b1c5e713490d76368853886b31a0422d43578e2e308a1a5c2c319910d162b4840c806b221c6124033806600d217bc5d706e228f2173cdb50d763232171cd5d22ea2eb216dc70f05ba19340d942d79056226c2f692868073035c01c42c58d0213e215ec28d248d09de56d831b170d09763419208825b0e04949407b825a01ec2088de684a7399c18793b10fb1015696b805521c20e32114c65b2931089618c8b988343367c724416f8ad225f20b4c3592add05962ec886e82b7148416f8cb682b30e242bf851d0a4230041a98467035a4dac601935b212630ea09dc57b116d04e6249930f034104d634b8855113e507207ac2c501e904ce1018276825b3354368949d0409044e28e82bc8223041c8d040db88fa0bda069d5530c2e4d5c3fa40cb86323a1a062c30f05020c6c99340c388aa1e9205dd4f9191502de60c850d18a102d62d3825d2a7502a680b90bd0c2e42aa03ad0190c2642b2039c50d141501c66848f98808f0bf4828403588aa10b41e2807080632344019842d1bc500060238ffb194e011c7fd80311ed200042de8fff1ffa467c7fa807307f20f848008ff7195e1fbc3bd88d71cfe00d47e440019cfe3ff40238ffb233e3fd40188f69000203f42628eeb02de446c1fe80750b0615dc0a48f4901523fe424f91de81534c3c6fa842b17ba14dc2cb8ffe80eb00c47b48ffd01fa3bac88d930f19ea054a023d30f0002011c13d8ff480e302bca7e8070808f00049838df500ea005c00c803d1f9239fc05490010bde01cc7e8842d006600c47b48047016a02dc7fb87e907ca0dec2628ffc816f10b405780311ed21d744048897090604c409c85a305ce3d2205ac42d006600c47b483a9068a044c1bb88c50fca46bc3f68fff11a213a48898eea8153000402a83fb07ce3ff46818ff6808f116422b9003235e3ffa018c031008d01d6000804c806333d40008e7f02023ff450791b51fea3d2473f813325023ffc03983c307ee0f947fd8461016616ac018930f1be901ce0008054808f3bac07d8e7e806310b48748896801f03b44b74001816e02fc6fa8f69000204ec73f4001816e37d40618ffb00023fd4216800f1ffa02fc7b485ad01b602a444b87630f9e122a000c001044a3fda000c0b71bea02fc7b4800f1ffa00040618ffb008e3fd40188421084e3fe41ab9475025a14b47a4813502b201cc08880cb01a64a0477540738f0a1f3c694403181863fec05f8f69016e37d40078ffd0062234a023c0bf1ed202dc6fa80c31ff610b446988090fd24e2c73f400f8002003c7fb80b71bea46d47fa80c31ff610b405f8f6901863fec22a80db0152058c2d184830063201c3ad8164801f036c1f281988003030c7fd8fff000216ac00740019ffe00047fb80b71bea003c02d804b01863fec06d8d4f00e6030c7fd845701b603047f7825704a63fcc7f680471012201c8f592e70eb600c47fc834b084e4e343af840709d23d242968eeb05fa05d2018c0c31ff602a404b80b500623f240db8ce91fb2087c17e80c500e902d6210842d221e0d5c7fa4073a00602ec02d804b01863fec22b80db0152096405a88050fc6218c0b482da800301cc7ff80c31ff6115c00087630f9e011c05dc0c11fdd00067ff800101763fe41ae80c1017e3fbc7b4825920060b5c88740c5826a3d2205dc0c31ff6115c0ad880725ce1d6c1148fef017603146fa8f69084e0592114c0c31ff6095c1298ff31fda02dc6fa8229044a3fd2114d2f9112e14b429b813113763d22112c09906aa0f741dc415b81b6)) (q (ReplayFast.packedGroup 6 0x43c0238abd1b9a0f22023c0470866111a023c10f00b2018402d805f24ca3824075821304220464023922f0506388471f859b043908e611c8011048a106c5ef8ab2848b01dc00882391466106c04c847325c6053411e82ff249d08f602d805f1c22383c39c8e02847301dc02d801100c2017c70480eb05fa388411c92e302aa37942ac823d033a38ea11ec05d00c2016c02f87391c7e11b471b85ab11ea245c496893b066a1a0c693423980ee016c03080eb00be382417e8e210232004402d806100be382495e859d046738fc10ec7391c75004603b8c710aee01dc02e805b00be23f40088dc522ca372c18c88e4823723bc18c88d881e70e344a4407780ee01f40264011802224fa074c05d00be483c07488f1074e236a074c82300ba0184687401180ba017c09088fd11ca0e9c18c823280130174030805f0e8615f40048011175e046c122823f01d23d3c0a38e851ee603cc080902481e7148c06b82b281d300443a194df0afa03a4519836b0b92148c96b40e98e860044a6f9449175e08fc318805d00be2e8c10e80e90a9a4fe42ca80f31d9a3d3402f805d1e964b5c326852324a625243508f511ea6138c54f860f124e244449484c5097a1d2a10ec743002215f4122807d00b208740a389b1005230b210ec57d0e86173495b85230869046e3a1801129be15f4318805b00be046c63c86232892346c10e854d1c1e33d46d684e91255087631194491a361d0c02d805f146653541b58e051c1617241e28523120e241208dc11b00c2016c0088baf047a37c411c8e1703ea37e469893b8823700445d7823d047215f402e805b0236371c0a88dc1043a4ee40fa8dc2843b06540c98011175e08f42be874304220d448ef85c90a46035c89a411b80222ebc11e874329be15f408d812105fe28cc1b5841d0b921c14159411b84a6046c2a68d0519ea1d0c00894df19624ee413d80a5082a0bec10e427ba892016c20c83652876252413d892b059a25346df42cd80b613a471a87391c3d09ee6fe8e470c2e38c2129d4012842466a008c06100b6017c38c87170d7e004465d82cd1985004635f879b0e2e1c6404191cb04a6011c10e8011014a106a129c6bf2362018402f8cd91a6e21246058d3c80131d0c030805b00be002435f9235197634dc8e591c318164ada004c0090afa2d4a004c57d0e86148c22d80092ae6094c21f81470ba5094e2be8155032a09ea004c64d08b60f444a4852317be2ebc2be805b00be00ec0a980091f3612441298e0d0cda4e8ca248dfb1c8a185c71742538cfe016c12980fd1b65094e02d805f098a22ec47688cd05020c6c129449180c2016c71c80fd1b6d116e291857d0e864d742498491194606544a38b8f04f64c3c0a9837908b630ba166d42105990c4e9e386be84671f344519239125508ae2b38565115906ae0d58bdf193506ae0d58a7b17220af444187e11c2a2e441878d49039208cc15e88790f5e0a6418085490402317c63d826d05021c741154233857a27b40d58b9104660a0453d423391061f840d5899d14322e420d5c18b035506b614c8de914ca48420d5cc9119320af443c8847051a0a640acd25b269501fe14d883480cb08cc344821f0dee01940d581ad051a0af443c8847062616042f5829904462f341ab81c908ce27242fc807f06ce0ff40ac852a862706b415e8879108e0a3411981ab0b020194344821f0bd61bdc14c8223179a0d5c60e41ad835608cc10f86f705be0ab20adc15b008506ae00a82bd10f2211c34486dd051a019410f8799223a08cc0d58b7b1ada4a320d5c015057a220c3f08879108e0a341198733251a35b4a0a40658466019410f85eb0dee0c4c00a82bd10f2220c3f082311346125c24e81ab035a205c33c449d902e267a24bc9911a2226ca119c065043e08cc187830b092e0c4c59884a310d5125e4cc89e313250c4e10f81828467005414680bd0d122372032c1cb0262087c2f58d4906261a2400a828d0d6248cc72a92470ace02f434488791106211c3f085f30baa01945bd8233170d0196032926a8467528c5dd42319a92072411880150d0e0a3424b823306262b4a119c4971a9207241188015051a12744cc830f05020af41198878893b35240e486872466005414682990aca16ec61089af0f320c3c4ce86dd057a1bd49b7887d0d6e45344cb44979a9207241188015051a1bdc3439233092e25844b286dd057a15942dd86f5223a22044d7880f10fa040c097898d0b61125e00a86871a9207242b68c210f2e0c4415e8881101e30dc50242318842289ca52823112c62894351804508421b541a087d914861daa118c68b084252945138d4903921b54391876b0fc221e424b87b1046212741408aa7295512766a486c71a8e0fc46bd4497933608d415e897684631b543d8823104022f8c1408b7d170a2bf43ce82bd1521124624986fc89171c6454244899912078c56e448580565464a4e41b9a03e06e40154483854e060a240cb9f24321414a82447582e644820dcc1b9036e510c8a4447187ce4dda22cc45911311186078945f0b990926a2093ad0491116e013858308264c3c4e4445988ea2be432f91268873193c3d0437ba61e47241274345868a2ae212dd0a92172071630b90148223044427981070dee3b5c1bd825b087207144ab818b134626343428914887313cc76b84391a92) (q (ReplayFast.packedGroup 6 0x23419041a58e86035c0d2419f8bbe06ba0cbc121108215dc3a7409b93b2073c6e940938d0a2cf2001c5e10dea0a340018d4902864d9ca76865d24d21c9c14c85fd03a208dc1208e2d21de0d74049809b013e22aca4394f7000e067c2d08c1080c7117c87086088007000c2f086f5051a1bdc6a4814303160744205865d0312149c1778ec500c6360c1b1802b0a1e3cd446b8b748007000c18a85e10dea0a340a1865d03120b1c75c863e80071bd40a180030e4e0ef2001c18b1a9208340a1818929da102c0e882990bc21bd400181bd086e1e7c049809b032e22ca0dec2990dee0b646a881bd0f3108360a194ed29b5000e14c90ef028653b420581d10bc21bd42be8bd7242e037c67a843706b6000c9ad41bdaad61eda046c20d03790026004808c840b00248e741e980121cd20dfc00924f506f60049240831306240de80038cba000a0dec65d0bc2062430187271652281c37a82a526360ed487c41898702281c1c98c61055d05de2c586e70ab6099c1cf880282eb1bd48be81e90c79050e8c482dd1d1d04ae6c78103820601944ef4125839a374a091c57d0b9104169d4824881ff46940df40e9872a03a2079c31d052a1b5c37484a70b1648e427a82d7025503ae36b86d9157d03a63a1851f07a6358206dc5890b1a2b1a042ca21031e298a030c0ab1701017e241915680bb055c862405b9906078c56c4059871e11ac217862b0d8e16d42cb8d8f03362d441448f8280a70d9c09f400980b2002400a8053129501664a58009002a016442d887b05790166004801500be252402e8061128e0af443c87c9104a03ac38c82a121de016c0048059096e12d4168405f80c2017c9f5407b858655aa02dc9370a8624aa029c2bd19ca339a004c8fd00a6002406d8311129e017402d818500f622d49e887d90f12338c0a188c10ac215ac45f8d35117501ee06d800900a60614188894f00ba016c16e807b118238cc4ea88bb09e622f42b580e5094e132c3c5814280f7002402980db19c61e444218c371179014e06d831100ba016c02f828100f6014c117871d02861e3c3ef926a80f7061406d4053884a1f7493540098012014c02e806100f624b404287871046150c4924085801201ec02980db125a158447a831100ba016c0c2814280f7253c3a180db00a60174030805f00f6218442f87cd101a021407480f30ac2150c47783112736251a079c05300ba018402f88f112620c441d3939b11b615642b688b7122503a602989370d1e253c3a1807b10be203443087cd00ba018466b89210af24b14075408580ba01844998543125101ee2f1894b129e018402f93eb01d10026029800900ba018404288a9115e343c07f882d114a1f3403d8ac5129d0216029805d00c2021418888f11a1e20a43fe88f9129e018402f8ce727d623dc074c229129102162b3805300ba018402d808511e2343c4168791030e050a042c053129e01740308ce303121e1c3c7882301d21f7c6878ac5010a0cf206dc0091161014e4a5805301b603ae02e805f11ca0e9c47e40db80c2017c3e587fd19ce4fac4a4894f0452251a03dc00900ba017c45383a71151014e47e8053129601ec48e894f01b60024189806100be22c449f83110ada15c49cd9333128d036e3a1893e80f70024115807b1162018402f831119c61e343c887fd01d501ee341891c80a723f44a7857500120c4c3488d4d00f612dc25a805280f703cc06d894f00b2017402d80250032009c154812515ea38646ac807b04f5036e0798585129e15d400483130d22353406d80bd00a615d42098383024618d206dc00900c2017c458893f12960414029831103121e449cd8843128e036c2d940f3929e15d400483130d223534a2585510826014e4a7800900b2018402f88b1127e252c08283110ace1e349cd87fd128e4fac02980f2823714745fe40119a7e0eec1098205037900264a78009002103fe18d805d00c2343c921920c810b0c6c46740478de60212008c0110306011a075c67b0d561c8a03bc6f127bd011e02e805f008e23f44728c310dce24aa023c93f0b1624aa008c17700ee03fc075805b00c2017c7048047002238848d18c348023018407f805b00ee004410e8e3e802301dc02d806101fe011c07588711c4205dc00881751b6e08e471d811b09d213847158e3919a638a411e823318ce1a3c9a8423d80b6018402f84031c1108ce02d806100be382431c86271bf238f42f78df1235607e470b421d847208720bbc011008e01dc07f823900b6018405280eb02ea36dc71d92251c4205dc23b82831c5505de030805b046503fe0238011047a02940518473065a03fc0bb423d8472011c0088077048a05dc63c823d00b6017c4388e03054e4a9c9428252854f017c02d8c7902ea36b470791051a360a0e274811a84a7466c013910b1b0a105a11ec0a11b4905de03b8c7900b6017c65d8047002208f48e2832902ee4a9c379841c847b01dc11c823c848b011c00893c1048a341407fc253047201dc02e805b1bae03fc6ec427b85ba3722122c0470022500211cc0110b2d011e03b8239008e017402d805f012a028c08c8dc51b724ad49d2404780ee08e42c1804702a503fe39c8dca808f08e4574807700b6017c02382fd254e380489691b90e12376c6d680ff1c19011e1538047012e029401a4047823a01dc008823915d2) (ReplayFast.packedGroup 6 0x4c8c01c409b87fa1e9c28a8043073a2ad464f408d820e2d32023c047013630e40a18c5b05c2001c9cf8c0917be325c08382bd022221e4412808d0af214746a282eb0071023662d8c850aca13fc64282bd1102203c62d86e1128a0ad45518a311b0e34b48a8826505521a6405988530119026e02382a10136050c1e181a518662ee461e85df07b2310c08382bd0dbe21e443f8877153e21643fc90d90656539ca84861b26920c543418cfb03da0c020d2c09b04f6310c001809b187a0a846218107057a21e443b8a9f10b243641959509062a3c7c1808c1704020ffc9f5409b83aa1a3c04d81a5049e19141e792d6834b1a3c08582112729042ea538a94808f324c61f810b01361a3c38c81a5079e359464c8c6303320eac15087190de6189460786eb1916126c68a85650b1613f48338d6b062a011a0d2c645013723841508719013643ba0c3c1cd053905a683290630a6e3d5a09ac007017904ae2178e9a821f193462f410b800e050a056c6d71471001e65a8007002a275c09a80ad1a7200e400383890afe277402c85b5021e042c280810b02d219fc348846313a604aa0b4c4ab02d20ffc222847d050e2bba0b4c169069e061c4bd4135800e1a6c217857f0712136c25984dd09e6001c0568d39007227240418015130e043c09a8acf15ce2a6450186d7061609e209ac987026a31745928a610dae0c2c13f413589de2d02087cb3115be23fc62b40ad9a7202b409a8389021e15fc63594350106060a09ac0070d3502b64eb8007002a02b4348868d0cfe34e44ee85b5192e1b5c428812b09e60a2a095c76b107604d2056c57f0e8a4b12020c83b186e27c2003c3890d8e2f7c0f28bcd0256124c0cd80ad034a12341c4857f0082137426d83df07ea1b34003817518a502b609583890afe239c29980ac83cb10bc0d2812b09260e242bf8bdf1802136c3a284670d922ba449a8441139102b61c480ad07ea2bfa0d2c6910afe0e248fe8cfc826b3974647412b9a720e242bf812b07124c3c1bc8c6b083d04ae04c91c90c7504564b68ef4800f0a3437b86c726da165c09580071f8503ce136803881570a04522408ba942223202ec6d100b901860168f8680732e04030803918e90216378874305b500e615280ab022a022c01c80f306361ba405e8229026a02145314135800e2d2208ac64d034902ae0558ad718f6045453480c50d2e31f208ac2a5022a022c202860a822b018463a40f381562b5a030c06101572f7c152406195ae03cc05582c5054a0c6c15a85eb01161a4c0f28329051201846a18baf14d21b5c0e58a3b0e0229bc10182b281e702ac53486d7054a02ac04580f3058a0c6c5a48235147630ac2c287d9017a328c4238a5b033103ce06b82ac8157022c152831b01562fec09a8c6d01e60454615818f0f723132079c08b054a02ac5fd813518da2cb418481e7058e02f461580f31899079e045858316a504d62c187430586260488840ab884202ac2b282a50116194463682c703cd02ae04582a5015604fc16390e0815702ac615837118fa348c42687ff0ee23132055c08b054a0c6c32486550156066409a82c78a4203d42598514826b0a9437893c518da30ac62692391ace1eaa097c64f0269035e65a80d6810b168c52b812f010a140440142c58d1229a2161c0830d22328c249840e8567060c58442a98e420cd49f442a599020aa40c58c75056631f46408015057a21e44238107054a4d2a159cc810dba0aa400a82bd10f22164423810701160b1463e42a9aa0e320400a82bd11061f8443c87af170229a418780611cce1ccc18a8b2d06923522153c30905e9046e6b9811a854b07240458bfb0532050c60083e118550a160ea8e5b05a61a3c14d9135054a2ee414282132a2e0d2c08242a582860dba13dc6610de64f12124c37112e20ee2055c64f18f5022e05581b30116193413d89db15ae2e046368b9b1899022e5c0827b011631ec56b864f049109ee5ef80aa8117022c63a4249826a31f20d9cbb701d3050c0d9408b81160e6c04580ab07b2276c6158c4d15ae08ac5c040ab84f63202045c27b1902022c12483cf015653b47319507017a30ac6268c7d18f6001c36c86e70dc502ae04583cf0492276ca808c2b07663132045c0e91d6203a40a1828914d22fec4ed8ad7170202aca80806d063628ec6a08cbd01160ca2074c27b19020a944f280e90dfd0a965c0827b054a32040a18a6915ae30ac5a482f10a3e001a152c143054a0c6c56b42a594d21b64a838a3a84f7005415e88830fc209ec5968b811272276a141c681076109ee13d8015057a21e4423828d18fa23ac9a5427b98ea3a6c14d818b020e491c43b90d910f22164124950713b631f4620950917ee53b463d4253800606aa124c9db06222e02122c959136908c61188eb4836f06dc6a4424180b2050a11ec3dd0a8108e634b8c928123020c34884930122103c6688d171196151211bc30929dd08ce2bb86910106104c1be844c845f0394676422b830a4a5496793d0843b4b8c5d541e58e322ebc0c1409d8bae0c7414a86e503c6193c04e81270f7e1f0c3f987f909ca187a049c111037501a60498a14804715ec011849300d102a62eb864f03c901d603a80a8841b02ec2859548839f15843b541bd93121a144a941af84aa317c0d7863680eb01d4308860f202506be5338d9a811b))))) (q (q (q (ReplayFast.packedGroup 6 0x100462c40538a16341c440880f10f220944098c4e804708ec158401783b23522008c015051a0af443c884700a635240e4934b10f6004404484af007212cc25886d10046005c36a815703722c04425405380a6072404840538046005415e8011002e21e4423828d0d0e014c2fc4091a44e022600a91890022008c343828d057a21e44238e9b011235240e485f906ce494c0cd85f30bb617742ea8d7907860a6443b881b21b20ad458a86c709b23904394803909e61b4c37a82cf13c2317c1768f6f29ea034c67f40898b022c546004023804607fc6074011802a008c14685eb273e0af443c88470112024c00885f303923522008c091004617ac9cf82bd10f2005c2ec8b0d12322d641508af1136e004406a803904da2fba008c01110c9024e04482bd10f6008c2f586d5273e024460780930eca0c245ad4093851a0af443c88471a460da41b9934b0dba21dc01184bf03520a5c5ad82bd11061f8443b90d92682357493380cb08ca02c40af825912360812048c2bd10f2211c14686f7009e0992044c02317ca008c15e8017011202441508093007219441368c1e8127238400840919d7e0a64044801702ae008c5d082bd10f22164423887b051a1b54425876b00722e8c61f8d23269610a40e48cdb091e0a3c1008a9f038e36f2044c02317420af443c8847051a1b546a481c9269602244de876a811335f4146802317420af443c88471a9207242f985d51af24d2c43d80170daa074c0e681ab0dea1e7c01c9231138a0c445b44023802a008c74d80070dee005c1468027057a21e4423829902b21a4404484931c0e00e405c89ee8113005c00a828d057a21e442382991d36001c01181590dee009c36a80bd0156024a013c0270d22160c0418b230466356c38c89c88047005414c82bd10f2211c146815900450206348857b092611146cb810a804700540118e9b000e0a6400b82bd10ee436437b8089030e02440558081007202e44e2855d04da273a05cc6dd27e230fa055ce9b000e005c37b874519ba00e43f58c8a810315d4040802b15163494a2540918dee005c00a82bd10f23a6c0118089000e220c3f086d51602024c38e89ef1bc20242049cb0111061f8443d85eb0eca36444f789391679024658d893916d1022614c86910b06020c0ab8089011602448918746811705f400f802a81131a4418b829902ae02248a286328113020c2c1815513fa45748e992a680473a6c0038017057a21e4423828d0d2217ac4708529004607249a588e3127a2ec447d40658aa200e200bc015057a21e442380650ca6022400b8093297a2cf2044c065002a0af443c88470ca652f45ca4065802e02242f586d51d36022c2d18015057a21e44418dd10fc201940d68007017a35fc3b540658116168c3298e9b011217ac57d8065026a2372045ca29011629c40cb8089039e0c64329924711061f8419d8e9b000e29542f58015065609647c480b125f611940af858510ee21e442381810dba02ac24992b711ba02e4395803916c6008c7038b670056068c53e8d23097e0da41b98297118608120e7c017142906de2c08357183a0ac2032c089002a019451182bd1436374443c4197811600540cb82bd11061f8443c8653053206dc5b583e116b506de3298017036e0f8467841b799c22c3a0d6ca09063209e20cbc0170bd63a6c0c6d24d049d02ae2f58d7e8117022c00a80891d36065c003851d1a92072405590bf057a21e4423828d0daa17e41b38cc50207073c01c40ab9d36065c00385eb01561a1c12240ab8daa022400a828d057a21ec43c8847032e3a6c00381031a92072400b85f9035a02ac18c897e820725545aa8991035a4a32049c2bd072e220a045c015051a005c04485eb00ca288c59881031f11005e00a828d0bd6022400b8d7f11b9005e00b8183017a063400a82bd10f2211c1468d490ade180200bc093032e022c00b418d800e3a6a045c4af0af2005438c85eb1a92072404586f5057a21e4423828d1d3606ac0c69252802f065c2f58017036e2f8a0d6c36706da48c40cc93b30071065e0cb8015057a220c3f081ad040e15ac4b4420796d6083c4ad41ad802a0af444187e10112081c0d68b6b041f11fc5cb4207802a0a3457b88dc835b0af443c88131a95065e00a82bd10f2022491f8015057a21e44098847051a115ca5e89ef252a30fa05cc55d1aa10226750808904de0a3415e88790532211c15881c926962fc2044c71904de0af443c884705320a34044871f0bd61bdc5e681c908ce395491985f30356175437a86d3097206b40cb40898e3e17ac74d8007040e005414682bd10f2211c1188c010446160443e8089007a076a044c01b004a02e40c18088840f1b7474d85eb0a3a005c3298d47040d005e74d851d07f6005c0ed8d48840f3a6c38f85eb00361bec43c8847041e35249c98be30f3102ae1b386530bd6081c0558a4304fe0a2c6d4827885173a6c5b588e924a6237412784af098d09fe1038065147e286c50485a51bda16a497d40ab840e194c2f58a4316b602ac13c8751098621ca13cc0ab067509963438d18849f147404d42358e521c9c38c8a110f360542114c00703cd080e187898709ed07b6541916883cf050c52e41778a0205da0b3c14302cd00462bb81211a7e1524179890b042200442c98cf716f2379a0f2c0251aa506960ab87468167) (ReplayFast.packedGroup 6 0x89e06583ff292e083c37a92ed1b2905f618a80cb054e048418386d10d8a1b3c15082c500720ffca24817d10ba525c13a8647041d015614282450196015407982270172040c200829100f20a84183820119b6217c40682e68523040c2008285048a176436b82910d760a4c9558303101a0c54450920c844f089c05c4291820610040eb8178844f0a4408480550ab6032c03c82cd11362094939822702150b362c48cf302510a462c4811d0522209441d826b0252284c04542918522156c084822701950a465d4810284d703d40a142278802343ca1c813482fb0c1c182817f0521020e09082a705990156443829b0d22160c04183bb044e05f455e8055091a125401a82ed014e445413592a685db046499092b51b7101562c18054826f023411281df05da483c09b88d71b0904de09b8b43204236e2015c0830b061a4400f83bb02fa00ac19881e685db1f5c094808d1aba06046c2406d812201b405542eb804a03d2173c0b9218605e2032c2a500c90b96280858b06360b9a16ec047054a135a16dc64928f64f1437982d995d6193c57240f38ab6157c07942d787860dda16ac3c30759066632a819885a70eac0cc42d18a5a12e2167c52d083500e62a98038859b155401c42c58aae00e2161c41500710af62c980388243048401c42b3896a00e2154c4b700710a9e2bb8038854b15cc01c42998ae200e214bc7170071075e37381d68137255c04d418d80b20632124c68704910a164438284818714741fd40af878a02ba02cc3cf00b102be05780c2800b1b2c002428f86ca14ba146c14303710a2e57887d9172d09fe145827f000e3a3a145c1030ada035213fc08b0ad6035213ccef309d2137c778426fa06e3d5429b903c84db3f6c0fa903284cb3e149bd8f670c26317a06ec64f01b909662798c28823f047c01c425382263a3a127c1bd2061080e0c288668007000c10142458006325a120c00304810106001804080b3000c02c423380062cca118c0030901089600182248447000c4e6420f8006326a066c00301990836001830c840f000c4284205800626520ffc0031419077e0018a1e83b3000c2fa41d3800628aa0e7c003159507360018b50838f000c52341bd800621d20dcc003155d06b600189228357000c2c741a9800652fa0d1c003173d065e001891e8317000c4a84179800631920acc003164904d60018c568257000c582412980062e62088c00317cd042e0018bf2820f000c5ae41038006304a079c0031809035600189f081a7000c4b540cb8006327205cc003191d02ae0018b108123000c50b408d80062d02045c00318850226001882729d6325a03cc00315dd01a60018a8080a708e46484047895e00e201dc71905421b4a013c5e50561005e53d8281172100561408aac8023152401c40038006004400a867f0d1a00ec08388dd017a04ac6ce4015802e004400180270ab2062c00a94db1aa200ee008800303162cec008818b105d009e2ac818b1d36005415e88790daa001c2c1857500723adc10680bb0f8a5524784805307ae06f200bc01103163a6c00a82bd11061f8443c86f700061b5400b8027000e02f43a292c50f321dac05d87c500d236643998968804f005c008818b00061bdc00a874529b61cc496287170f3218546a84017802235240c580170076235c0aa40178022352474d838b00f24722001c1070dba000c00b8089004e536c75880468113005c00180111d36257c36e81071cc629e4a6d8047905e447200bc18b0021000e008818b0022041c9238d4903a204ac0018a7d187e009ca6d8c0f0ad223741858b3d0536318c41b80f2800700440958e9b020e491c43c8859000600e400b8c1729da0ffc023858d18be35c452f4047820e491c43c8825011a0e8454f4017802204ac08394db0ca223740088107248e21dc86c887910b2005475082992a12094a001c011025635240e88017020e491c43b90d910f221643e486dd004e536c00a8299000620dc750911d16e2011c2c2928b136214f408485ff1722414c53d4047a9024d045c840279d3604e4008c011004e27a474d808b0112011c01380071a923954055809103bd02ae0088107000e290c35988dc8123041c08880470112009c6a4846701221614a308179025221f4a5186db27261be46778877062a4632048c0470112001c6a48e551486022c00a82bd10f20244a518ca10832024e04c804c81231b54081408b808e009c0088a268113011c0138011144e35fc08881071abe0044044856b1871022600889e8808f009c044801113d20054023875318b50226013810700220244088808906320fb44f4408980222e32013c011004e011400a82991afe0af444187e110ee436443c88590f5e00445c68c9314ee499c1878e6701220c54a8484510a920c0c648956b02321bd416a4027802a004408386f701121a4404185830a763a6c14c8157171a0a9c0488027011502269cf8011020e3a6c0448ba301ea03540488b8d00220c2446e8b3f1871022600a8299273e0af443d80110daa00e40498bff0eca005415e887721b2041c05580890b124fdc048934105ca29045bb40ab80223212049ce9b0afa024c00f80f500222f8401c8015057a0a64136801118b5024e74d939f002a0af443d80110daa06345f08765002202441848b8c8123004459a408990f60044136949f17da)) (q (ReplayFast.packedGroup 6 0x32a041c04f00d649340018245041e029c0ac812b01220b4c09f8113000e0d9c59882330a02020c055818f0d0e11242d840a7841e013c035824502f20b4c600812903920c6406e80ca811301ac0018245014e083c0448b7706ea0562053c04f00d6087c011c2ad01d2000c02780071802056c23386f500450226027806b048a1a2400181cf043e175c1698007180206340e4846700461b0c99f83670bee21bc42780830fc21ccc094406b80d60224051c129003e0354046820d03b2091436b827f0e461f8449c406b811201a409481c7040e09fc12280d50dae01aa049c1cd172d022e36b827f0ece109408181291aaa0352044c27f048a013c0038089040e01a406585d903322702044c089009e001c13040898112013c003866880a3050c365815700a1022600f804f000e050c0dc832901d24182041cb310aca02aa032c04700c9008e0278059000e008c60080f5196e0aac0db40818a3a0b7203dc0a122e501e627d8d81090d01b6905858b262d013e118804f04fe022c09480d50db201e400f806d011901e6118804f0116035409480cd0515013e045812900f208c40a18023011a013c081813700d201ec0e481cb1706091203dc1330195013e011808d044a077c09486d90ad22e9c3b694c3046e1f9c3ff80cd009e2f340ea824506e209249598101099101e603c807b011901e609480790102020c08185690115020e18482e1065206e411882df1aae00b4433408185c20ca40dc82310102020c0e682890575020e170813681030b8419481b9017a020434885050a760b7c3de8b230cd209848304081839a01a462480ca80db061411b406b8e461ed43b587d903961ccc95184f700d9015625382f68083065458b401f8106068c06582450dae007c13f80d502520c443b387690ed61d9439187fd21b220543c880890506083c150818b0196007c0a1812500aa055c63b8179008202e202ac1430542007c06a83110dae09fc04580e500aa02e40498367040a033c040806b047652c40a24093811629d426740898106068c00f827f048a1b5c09480d5062201e418d820281070a6c699407b8046079a01cc1210071015614d8bf51a42050201dd08704b627d2015c1ad032d00960c7831915c1008e00f80230112000c0c1802b01961cbc33f829b110e519405181cd0512015403d803b02424e940d3831506460b2c6808093014e0af404183ff28924b0c323802481270654958403b8006008c00f888701460734144805500b20a6ca3280890e5e024c9d281a729720b2c680802905a200ea049c093000601640d588870536519408e8d010212008c05180890e32030c87786f50cba05d41b082d08187032c10781bd033e040a049c0030536519404940a38536007c1b7941f161501560c4824e8047297415080c3060e080418183150146022c00f80230006015409882e1020e1c7c1878143039a12a42ae85eb16ee29ac2c686e713f631fc39f912511361dfc3d78813104a1fa490587710a0650e4073834705ae0724215822c820f08c4051808b0db2008c2ae82a101860c0c18a801f0252073487d40c38046028c045855d0db2000c02a81070186050c1c08609039204a4187823109ed041e08e82a1110e0f2c00140c3823a0a84443800321f20ac2051c581110e000c14d94651496202c120838703a21292001c01f0006060a015c19302324ac2001c02b0112000a015c003045204a400f802300aa022c2ae802a804f048414d8027060d000e00f80030d26008a001c245003e06ec27980cb00aa1a2436b88870006041c187829b039613dc2ae811117a20ab406183fd0562042c28a82df036a0d9c373858d0d861edc6ba83150ead000e051855f048a1b5c02a801f00062dda051c0cb0802157c12285d90dae075ca1c829310521ff412e820104bd0226395801f0111023e14d8e191949015600f8068805709140fe80038396000a011c121110e1c641538731004600ac02a86d106060c1c1388eae80ab0a9c01c85bf029d00ae38c82a7003e028c15e803901061b441ff846f08e60c0c6ac80cb046252e418a9097004b525c10740238306007e0118315003e04840848055110e00ac0bc843b0205008e00f811d004609ac52e4023803e04840848055110e0a14122829b0602032c10085d9035600ac113885f101a438c081401fa74a0154011801f027616fc6dc401f80aa008c0478285048a032c2ec858502fa221c00f86d1060e08041098227218a217c045880d057e040a00fc055011e15f400f8024811f15f48f94025850a008c0bf8585062a091435480cb0542112c1838201037a1dda011c055110e0a14011808f1bd605a401284850052046c0f340258afa009408d81e482d315f459b408f80aa221c0158285048a0814142817d048a023c15083070402032c2ec822710b620644758d74811f015411f819503fe05f4443857d050a09146ac8ab3065e0b7c14986c50d9e023c13a80cb059e05a4ab883a506aa0b040d5864728f60d6211fc2a300a9089e12e810283ff01540c9832500aa15f40a8829b060e08ec1b740238da20154183802310d105f602a88870afa0a6c9d283bb003e0c1c242821105660b1401c82c302fe33dc5bc915480ab2ea402a82a702421d1496293a5050a09140ff8055054e048438c831502fa08fc17c8151227e05c41138b4b0105) (q (ReplayFast.packedGroup 6 0x28e29080028143197c00140978cc2000a047c70b000501ee384800280eb147c0014073a9be0554398807d048501860878002807f02044e3403b810225ca00ac03f0126018400a8073011e028200ac1b3012600ac00a803b0322029a00ac0030366018401585a3017a0004505807b0e160f941e685090d2a00549c1864100ea27d200ac02b036601ec1e6876107ca168c00a90431dfe3a4427480fb209608747bf407b800600ac98781b30b463aec07287371d5a101c03d85890e720a9c85c86a702a901ee001802b03664c3c2d18ebb01ca1cdc756840713ea1b942d7883d1072207c86c873b216a00ac4fa83cd00f6129c27681f103890056001802b00021c2c8da83cd0b16129c143822f0b5e1cdc41d8813002a27cc4ae918115221eac5434073805601ca030c0031a6202d4015829b02f6235c46380611eda3dfc0fc8aa1012d018669880b500560a6c0bd804d00c2063c05c850d16d5025e76e80a31f6900fe01581b3007e025c055803b1a620ca201dc0c31fba402401d81f72115030e001802b000202d419490871fba1c2c9c183c7211502d6015807e8157064404b802b014f000c00091c9118e1714843900920721c2c0fc908a812f06cc0158001014e0aac05580b502f602e4030c0030a46000438588d707ca472446380970132058c0308f2f1f6e03ec75e40b99d763cb446b8792816b000c0d980a700020aac0158a8f1416148c6bb8ebb01ca1cdc5d7820908d102ae001802b15c64ea43268a8e814f000c18a802b014e51046778a8f0c9a07c40f7809702d5029e0018315005600ec05385231a622a3a053cfe9202a07dc85b403b800600ac000870b0cbe3fa480a81f520920f9c06093091a6200ea01fc03f0056029c19480a3011e10f450540a7814e028a005c00b0435028e07e8658807f028c01f80a791ae34c201fc0a3012600ac07891191e2a394c01f8a0b098a3c82051c4f30056028c14d817b1dba040472940a380064c3c049802b01422a3c234944f0b96440c5d7916306861cda050c02d1f25024e0158329012317148e48d30811f023c2738f14811f03f4751408d8006513c2e5808f0531019600182a5008e13541bf840708b24ff4032408b800614840d940898006035c0004087803e15041af4083997e05cc652408196d6307c015808118662e6c561408180562b0c0018001183e03a4291864d16d60c6c3a18311030a03b46d193d105c616142c687db05321f0406385cd057205c40b681e3274a2c62035c781221501a691f839880730a9c01c40618d4a190403a808118be03b47988eff03f23bba02ec1210605016e1728ac28003000c5ef806b00ba016c00081f100d24e5467c405d80d20172000c0030366016c034865f01fe0184000405b80d6016a030d06103ee07e47eb88c72051016e02d915d00d20182040cc5f0b162b6a034c02b21620f34034831b021901a6858805b151e2ab40718a9680c7000c026866100a1016e8588003036601a402d864d2752018c4fa800103c60c7c556406380d2018c035d0b10651018e031806980061d0c8c385230285018e02d805d855e18b446b8be880b7000c3a181b30a4619da028c95d030501361258002804b47242084023803e28bc26b401f80061cb4011870d0d861c542c0801f0af2066c15282170de61bc42bf85590ec20a2407483cf1c3a290c027804d012e07c41288f851f060094551402380061cb401191870ec1008e50380510da212cc25881a50b02008c1f383f90afe32e4077857903360a941448219042e013a028c0ef09b1013e25d819b04a2108c021c5010b0e3ef2011c0e90006008c397872d0e221b04031402380061cb40748214803f0e6c397801f09b215fc0118cf5242a036401580f7030e028404a92850f5a021a015cbdf0005008e001872d21c2101c2bc82a5042e066c2bf85590e5e0d9c65c919f009a08f40779145049a025c9798e4d03922f7c2e281af273e008c01289df00a62a8c7e240258dae193c128826313da395c5754023822a02d402d8277289a44c40d0813d2255007e01f84d88007013c001839b009e000c02c8241039a0a240f382df051a2042001c01f00d6000c0e981a3004a04a405380510046091436b804f031a03cc0d480430ed213cc12c881b19fe04d200fc0510146013c926801f014e014409f83f10135009602881d90056009410382450dae09fc39187e100ba034c0498128804b00ac04080830252014412286d7044602e401280688107013c053800300a20632040c003011900ae00f81df010209fc0278047014e014401580890106046a044c0510445020e040827f009e0bac0534081810602e40278081014d020e00f808d02520c6409482450dae2c7a02ec20700a20764045824480a30174044801f0106013c003828d00a20984334816720c10176044801f009e001c02e4089809e001c07481cd04c219a45df4083809e001c9268b1312e901760a1832880470224035804f0106008c048804f00d649340018581048a061c09f805d06ce029c0038c01031a04a407a8ab503920c2408b950f023e032c0ec80f302c9029e0358003051a01ac001814315350246044806b009e493400182450122029c129804f249a061c02e820a814f013c09f8367249a061c02e8581000e30040c680f5156a02ac0e48233022e543c084811f0a7e) (ReplayFast.packedGroup 6 0x8404d40299f2e007c00680cb0d86467c26a402191922352004c1b300122a3c07b8009151e15e4014802100ea0192014c009151e01d42bc81b300be1372004c1b300522ddc006805901a6001c62f804f00ae00845988c51158e2fac18486d70d0e1ba400484f12401015e02b8c54809f028c00f804f00cb0fac26e404f8146007c00680cb0d860fa2014c00d005206cc051801f09ba135c1f580dc805300a4027805780ea15e400681b30112041c760404f80520ca404580050236013c02f808704aa058c02b404f803e001426a804725c6085c08a8254805300840458029005f085c16e4029801a06cc069808b00460224598832904aa01940148115013e026c2c6802f289a4032010c00d0af201d42e9400d8e5a012426e81b307220384024805f0056008c03b800700b21cb406380c305ba135c10b86d10562076c1a98779004200340c1809a801b0a24027800d026a037a070c1b30e5a1cac024853b01c20e440c38bf881c31cb402484dc81bf09947bd40778e5a012403b84dc8157085c7e18161015501de1ee81b2807301ec34a80df0536013405a8aeb155a2b9405080e700ee1b5c6c9864115ba1b3456683b70b16063c280859f02ee2aec01c897881bf01ec5758aad152e06cc0738add01c62b3206cc4c5027e11fa06bc02b15c901ee004869700562bb2004c009243501be0768b7680130024187831b0d2e0a0419d81e30fb61f0403d40098d2e29f434b800903c606cc18483110c1a27bc59e8c6301da044405a80a705ca30fc89484fb019a3bc2004c69714fa035c32786d700120c6c34b860d00de19fc3488c0f081216644f78a9f022206ca037c1e306360ad43068105201e01bc2e2837a81af002411c869712ba29f205cc4fb14bd002600480970365002611c81e306361a5c004807b857203b463140098dae175c00480b9052a078c18d86e50f861d543e087f911461f6c497833d03021a5c306807b18c633cc03494c50b1a047c15982a9166229c44a08ccf1a6101ee0c08cf30b0a01ec03482b518c653142c6811f052e2cc40e080a704f102e6372929d0f7e2dfa004c31b0d3a1b9435d81e316fe049c24c87c30f82057c3fc87db125e0cec025834d09ca00248f582d50365019e033800525e609cc20186a708ea11e465f80c30245020e1388d1c80bf0e441bf808303362e74003940502e2017c04d40ab8b122b42041c01f09ae1b0c16e8007018603a41f78107010500060858000814f2254000408fa68a000203ec0b9000101ee055800080d3023c000404980f60002002c005014206ca006c0490e82153c2e740058056001400685c3077e0f7c971915d014e07ac35285e901ad0016034800d09e60604042819b00fa00142ac85810b060a9c0a4802b02324e94750807f9486037c03f876b01b212a43ec8a8f022e2d5c5978b8481bf1b5c36c86af081a03ac0228a9303da306206cca430b1249fa002c02b0009029e053932a81774c3c746407f96d611fca704005810a457400281eb234a0a72002c0851d1603c404292e3033645747ea86a5014e001431f80e1120636340a9407d810a4b8c8ae819b014e01f4015888700fe0a6c1dd913f067204741d1407d8002003404292e30336029c015811900f6036405d807d02ae446203ec0010336457405386d105562e7401a8c73094201f201ac02b006a117205dc6cb0176122a06cd181291e537a05dc28f203501a6006808522ba4b8c0d9802b0bc2029c35283e301b246941ed8430806b0ed40d9400d8056029c06580c322ba00340c381eb0942066ca71806902324b8c392872b0d4a1904002863f02ae0d8415883af00be051c528400d814e032c061803503361cb426b80ff001a001c96b405b96d6016c60f40698186066c3968bc6806b01a45b580a7019648dc061819b29c6037c05d915d23c200ac08c92e314522ab45c6850d039600d408689ff234a3f7a034c0a7019648dc061819b29c6037c05e818101ea29541878069187103d605380cb246e030c0cd80bb005602f40c080f522ba478408c92e3033614341878309006a04ec4f9903a806b02fc01a40f5814e032c06194e301be03d4500862f14bd03d614083410fb248fc551812a81bf1cb4392872b014e03d42f08137025a43e406f8bd68177029c06580c3005602f40c08c330db2050456e8a71014e032c06180bb13f1050605380cb01862e2a07fc0ff09ae55cc0a3800c827f007c26e413d9cee39a40c881f91cc904ee1408a14826f025c229407d80fa070a09acb7727f6272a099c30300ba04241334131894e4c64509407391960a24972814b00e504ae0228ae526522e32094c691089d04966078697181900a60f781f100523aca08fc5850b1a0a6406185cc8237007c4b341198b8a32a206fc0df22cd031e0638000822f109c19f40818102270a067c3e707ca033a08ac01f0782222425884d4822700047f5808f1fd1000e13d8002810b02140014111858e000a03bc0770005043e2038002821710b4001410787a2000a006c00d0005040e193800281ff088400140f78d6a000a07ad445000503cea27800281d34f1400140e78c9a000a06ed4fb00050366a07800281af503400140d59a9a000a069c6710005033e8938002819b148c00140cb8e1a000a063c7070005030e3a1800281731c1400140ab8e06000a053c6f10005)))) (q (q (ReplayFast.packedGroup 6 0xac49cf8d8b0526029420c8013002e00843ba8125000500861369004802f001c50583cd13ea2a1c3758054802700040348a9100a6000a007c67501060bf48f9400b8002002c00292372232005c04b8019008a01ec0008ad511ae09f4034802b012634c488980210006019c7e68a0123aa227c30e400b8126001c005800f08fe13ec25d400f800e00040d980a1002e01ec3728097008a0f9c1f983f908fe01a40158013001e119c8e4809525e603e47e08ec701f63cda009c02b0392072c69889f2801f095c13e800100d219247b18e7b2a2a3f940898fe70162057457d837306d213040258455087219bc0df81e101a207a2005c00100d200b40778f951cd603647c74003a1223c7407e8eaa8003024c0058003004e03944d08001053601746988cef0056002c0128063199a2ddc00f8ead15d22e545ad885715590006000800d80560082000c00b001a000403e86c5003e00b41048f94801b002c00f802b0ec2002c5bb80030056009c00680ed0366039478b930f07ee0fc41f28db11e2a3c3c0198f10801b001c05e800d1549002e007800b00260a2401484a100021b1401f82b080530a2494288cb261e03044638cc7046a01cc0a6401380560084194802f005200ac0c882b1011e117498781b3006a0edc00980ce805f001c0c0802b261e235c3f882b10862491436886c5000202f48ae80bb1d5a070c153858301963a84279807e801734c446b8003001e013405a8d3100560a6c0bd800b004a533c059930f239200f49b6814d0132171408e8063059e43b4014802f00fa0fc45c9803101560c6c16c403181f6063c19b84891dd100be05a80031a62002c015829b02f647242e28029005e03ec19b81011e0100be0268003001e02d4015829b02f634c40058025261e3ab408791c90b8a00a40a6806326da4e7c08480b3004e00bc19980c901b60ba4551864f1a1500a60168070804b4c3c46b8cc0801f000c01380e5005625e418d8031009a02d4698800b004a00a4007400b8056002a018c0310006009c072802b12f20c6c4c590cd052a07b44e840318006009c072802b12f20c6c374827d050225a44ae89e90052262c86682950062094401281dd093100c6001802701ca00ac4bc86d9010a274404e89ec8053000c01380e512ba27a438c80b5004a021408189d113da26e427d80a8804b00ac0cd825100e217140124027800e00a413e802712ba2dac0158ac318720c6c0188329163a00b4003829516d60c2418d86e9095a126403d81dd187a00140384031800e00ac5618b6b009a30fc0978c3d01ce016c6194029800e00ac5618007006200a45b58c33031e00ac18d833f0fae436490682a7008202ec05983291eed010623d89fc807f15f402091c8804f009c018c0010d8a4c3c01482091981009e003847f05122dac01580031866063c013807d0d8a0ac4017c76111ae3e0407e8ed4804f001c0148b6b1866063c144847f036600ac9878ead01961d8427983f707e20f9401780bb11ae1ca46988026805f05540a68ddd1efe3de47bd819d26f600c2014c007007d009e00380bd08fe0a245b5802b14160ca4435903b1a8243ec7bb80490cfe555c87a819a80470a84099401f800e2dac27d8b76801b465407d8d6e8007000c015800d003e0a6c05a817b00460c541808211261e4e545e48d312392235c876813d066e393c73e8e97056e00e2011c01f053600ac0488003060200b410893950045007e0158329004200a4015802106524e0c4639452801b001c0158aad16d606cc5bb80ed00f213ec00f80c3001a033414c83290042118478b401f800e2dac25380bd00da2e2a001c007003e11fc015802f0536000c0068aad171612ec6ff822f00f20c5402e89a08007001c00f802f000611fc1408a5f0056280418d8d69045601e453889690532009a00fc289003e3a52017c02b005d007e0038003003e010c5c68c851872063c99c8c5a8087000c00f802b051200bc14d817b1c9e010c0378aac8087001c05e8043000e063c0568a552672297a021c007017a26fc5388add15e60c3ca4d401f8512000c0d98085019a0b6c021801f16ed010e076804309f63a4a021c007051200ac72782c9014e282c74440038056000c01780b5051201440cd8251027a1042017c32900420a24014c02d00473a247548e6b03f6235c73c4021968e06c2001c02b000e000c00680211586280456681b3094e13ec187813915722f040b74021800606cc007c007001a03340738289016a029c00f80ed001e13ec865847f187a01eca74401f94be018403d80c4801f3cd478081f91de100360038b6b16ee00ac0d98085016a029c27d8aad019a465c5c84003800e06cc06680e700060ca40068b6b155a2ddc5c8921b021a078c27d909127e6402a006c1b300062d1c00381b300060a24194800d08fe3a22006c1b3019a000c14483291d4a3a2414080b8801304841538150800f06cc00380a3003e135a003c00d000e1b0c04580ca800f01a400f81b309ae12cc00684dd06fe0e44003805900124b1444387470d25002601580090b46003c04581b300be0ff40cd400f8366028c00485a3005e06cc051801f00120ca400780211f2e00a46d08589008d008600780090b160f32007c1b301460b740d980a300120ca4007804f1f2d003e0d980a30046002400383cd0a02010c799818f001e) (q (ReplayFast.packedGroup 4 0x41d2010c1b3005a0064066800107f2005c2bd8022803300246444017806202fc079401198be13ec01240098366003c00080a1005600240088c5f0a12162c5c881310071004600086490056002403d850916ee00145664009801e00a40d98027005e063c0088c5f005600bc2d1807b0dca12b400b80190012162439d889d104218740104019805e010c0034009a61e0a9c05d8008802f00bc0218018802300bc0c7802b0b4600cc3738041002e038c1728d6f00f6006400383150a4a004201ac1b3004f028400040238db200ac0078aeb063627b460686670811005e0208033005e00b401a818f01c60b946b78017004e0c54011403d801e035a00fc03509f606cc007801f005613cc009803d18be010c5634045951e2cc414a86bd13d5010e3278004807701a4000400f801e06ca003c007007501060038442802b001c00a40138026043a01fc007081900f600380b6806b001c6194033800e02f2018c013153900be0038b6a805b001c0404029800e30e2013c007158100960038c3c8043001c561401b8026172200cc0071511005e0038b188027031c000400f812e0002002c07b03c60c6ca0e83d5113a1ae43dd4003801609f400080690c92001446b92370fe2446456a809707f2006c00c801d048e344c13480670252003c0158d312226) (ReplayFast.packedGroup 3 0x34c48e488d70132023200cc471000100560f980008027192400040098076003c00381b3000a0044004802b154a2ddc07684a70ec2007c3748b8500262e1c2eb81e3008a02d47784011800a003c01f4007805e00160d9802700120044003802b000219240028adc800f06cc008802b019a000432483f9002a005c2bd8299000a001c254802b000219240028007007a175c00c80e50689006601580010c9200144bc40158366033400083f90afa03cc0c088d71a6200043248011005601ec3728005095a2a5a008c009036600ac987801100320334000802107f20fcc1f3857d002a03cc04988d71a6227d483d8e25015e))) (q (ReplayFast.packedGroup 2 0x2c2eb81e305ee04943a6400b806a00145c840038012002c88c801d000602fc01082b1053e007c049857d0af60a6491d85b700d632fc335800d04dd002e0158009002a4c3c01d80190042007c049876101e60934144800b001a00da010c015007600248e488d7012a02642e5883101e5007e01d8009002a) (q (ReplayFast.packedGroup 1 0x140078b8c800300145bb800500562ab49878015000200ec00480070022004c01a86ef0006006c00b8153070a0ea4010924501aa19fc1588293094e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34577 : (runProg 6 (evenMask 217) (s34577,get4 s34577 0) p34577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R Z7595 u28 28),(R u1 Z3 1)⟩,⟨Z1023,(R (R Z5219 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1879,(R Z5734 u117 117),Z1879,Z1879⟩,⟨Z2605,(R Z6972 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z292,Z3863,Z7781,Z292⟩,⟨(R u20 Z1193 20),(R (R Z5310 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2041,(R (R Z5835 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u62 Z2777 62),(R Z7098 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4461 u96 96),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1495 u94 94),(R (R Z5517 u96 96) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u12 Z2249 12),Z6300,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3104,Z7244,Z3104,Z3104⟩⟩,⟨⟨Z758,Z4969,Z758,Z758⟩,⟨Z1741,(R (R (R Z5629 u56 56) u96 96) u120 120),Z1741,Z1741⟩,⟨(R u126 Z2393 126),Z6692,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7440,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7639,(R u65 Z29 65)⟩,⟨Z1077,(R Z5239 u96 96),Z1077,Z1077⟩,⟨Z1924,(R Z5759 u107 107),Z1924,Z1924⟩,⟨Z2640,Z7003,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3885,Z7812,(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R (R Z5434 u96 96) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),Z5890,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7139 u74 74),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z635,(R (R Z4579 u56 56) u120 120),Z635,Z635⟩,⟨Z1574,(R Z5551 u107 107),Z1574,Z1574⟩,⟨Z2282,Z6408,Z2282,Z2282⟩,⟨(R u62 Z3193 62),Z7267,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4988 u56 56) u96 96) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1761,Z5657,Z1761,Z1761⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6896 u74 74),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3509,Z7466,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7704,(R u65 Z67 65)⟩,⟨Z1115,Z5262,Z1115,Z1115⟩,⟨Z1966,(R Z5784 u117 117),Z1966,Z1966⟩,⟨Z2662,Z7031,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4227,Z7850,(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1366 u28 28),Z5468,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2145,Z6068,Z2145,Z2145⟩,⟨(R u121 Z2955 121),(R Z7166 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z675,(R (R Z4664 u56 56) u120 120),Z675,Z675⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5584 u56 56) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),Z6497,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7300,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5680,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2497,Z6918,Z2497,Z2497⟩,⟨Z3575,Z7485,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R Z7739 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5283 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5809 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2706,(R Z7063 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R Z436 u74 74),(R Z4405 u117 117),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1447,Z5494,Z1447,Z1447⟩,⟨Z2196,Z6212,Z2196,Z2196⟩,⟨(R u57 Z3021 57),Z7199,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4930,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z5609 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),Z6596,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,Z7400,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z921 20),Z5037,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u68 Z1851 68),Z5711,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2535 121),Z6938,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7537,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7600,(R u1 Z12 1)⟩,⟨Z1044,Z5224,Z1044,Z1044⟩,⟨Z1894,(R (R Z5740 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2611 u122 122),Z6976,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z296,Z3873,Z7788,Z296⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5421,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2055 u56 56),(R (R Z5844 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z2790 62),(R Z7119 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z599,(R Z4480 u107 107),Z599,Z599⟩,⟨(R u62 Z1504 62),Z5534,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2253,Z6324,Z2253,Z2253⟩,⟨Z3116,(R Z7248 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z774,(R Z4975 u117 117),Z774,Z774⟩,⟨Z1749,(R (R Z5634 u96 96) u117 117),Z1749,Z1749⟩,⟨(R u63 Z2404 63),(R Z6884 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3452,(R Z7448 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R Z7688 u28 28),(R u65 Z33 65)⟩,⟨Z1088,(R (R (R Z5244 u56 56) u96 96) u120 120),Z1088,Z1088⟩,⟨Z1929,(R Z5764 u117 117),Z1929,Z1929⟩,⟨Z2646,Z7010,Z2646,Z2646⟩⟩,⟨⟨Z334,(R Z4071 u96 96),Z7823,Z334⟩,⟨(R u121 Z1280 121),(R Z5438 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5918,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7143 u74 74),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z647,(R (R Z4607 u107 107) u117 117),Z647,Z647⟩,⟨(R (R Z1601 u96 96) u127 127),Z5561,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6432,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 Z3198 126),Z7279,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z819 1),Z4997,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,(R Z5663 u107 107),Z1765,Z1765⟩,⟨Z2461,(R Z6900 u74 74),Z2461,Z2461⟩,⟨Z3522,Z7472,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,Z7723,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5268 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1973,(R Z5791 u107 107),Z1973,Z1973⟩,⟨Z2666,Z7036,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),(R Z4320 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5475 u107 107),Z1373,Z1373⟩,⟨Z2157,(R Z6108 u74 74),Z2157,Z2157⟩,⟨(R u121 Z2959 121),(R Z7172 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z682,(R (R Z4699 u56 56) u120 120),Z682,Z682⟩,⟨(R u1 Z1668 1),(R Z5590 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2332,Z6509,Z2332,Z2332⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z864,Z5019,Z864,Z864⟩,⟨Z1821,(R Z5689 u117 117),Z1821,Z1821⟩,⟨Z2501,(R Z6922 u28 28),Z2501,Z2501⟩,⟨Z3591,(R Z7491 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R Z7752 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z5818,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7071 u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z493,(R Z4428 u96 96),Z493,Z493⟩,⟨Z1458,(R Z5499 u117 117),Z1458,Z1458⟩,⟨Z2207,Z6240,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7216,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4934 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R (R Z5613 u96 96) u117 117),Z1720,Z1720⟩,⟨(R u62 Z2365 62),Z6636,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,(R Z7413 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z961,(R (R Z5044 u56 56) u120 120),Z961,Z961⟩,⟨Z1855,(R Z5717 u107 107),Z1855,Z1855⟩,⟨(R u121 Z2548 121),Z6942,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7557,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7604,(R u1 Z16 1)⟩,⟨Z1051,Z5229,Z1051,Z1051⟩,⟨Z1899,(R Z5748 u117 117),Z1899,Z1899⟩,⟨Z2620,Z6981,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z317 7),Z3877,Z7793,(R u7 Z317 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5425,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2061,(R (R Z5854 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u126 Z2818 126),(R Z7123 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z621,(R Z4519 u107 107),Z621,Z621⟩,⟨(R u62 Z1516 62),Z5540,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2257 12),Z6348,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3120 u122 122),Z7258,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z782,(R Z4980 u96 96),Z782,Z782⟩,⟨Z1753,(R (R (R Z5644 u56 56) u96 96) u120 120),Z1753,Z1753⟩,⟨Z2423,(R Z6888 u74 74),Z2423,Z2423⟩,⟨Z3458,Z7455,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R Z7696 u28 28),(R u1 Z41 1)⟩,⟨Z1101,Z5250,Z1101,Z1101⟩,⟨Z1949,(R Z5770 u117 117),Z1949,Z1949⟩,⟨Z2652,Z7019,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4111 u56 56) u120 120),Z7829,(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5451 u56 56) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),(R Z6032 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),(R Z7153 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,Z4627,Z652,Z652⟩,⟨(R Z1605 u127 127),(R (R Z5569 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2302,Z6460,Z2302,Z2302⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7285,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z828 1),Z5004,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1790,(R Z5668 u117 117),Z1790,Z1790⟩,⟨(R Z2477 u64 64),Z6908,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,Z7476,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3787,Z7729,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1129,Z5272,Z1129,Z1129⟩,⟨Z1977,(R Z5796 u107 107),Z1977,Z1977⟩,⟨(R u20 Z2675 20),(R Z7044 u74 74),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z395 1),Z4340,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1377,Z5481,Z1377,Z1377⟩,⟨Z2163,(R Z6168 u74 74),Z2163,Z2163⟩,⟨(R u121 Z2963 121),Z7179,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4724 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1677 1),(R Z5598 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2342,Z6521,Z2342,Z2342⟩,⟨Z3333,Z7339,Z3333,Z3333⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1829,Z5696,Z1829,Z1829⟩,⟨Z2505,Z6926,Z2505,Z2505⟩,⟨Z3610,(R Z7512 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z269,Z3839,Z7769,Z269⟩,⟨(R u71 Z1169 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5823,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2731,(R Z7076 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4439 u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1469 u61 61),(R Z5509 u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2213,Z6260,Z2213,Z2213⟩,⟨(R u121 Z3046 121),Z7223,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4955,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R (R Z5618 u96 96) u107 107),Z1729,Z1729⟩,⟨(R u126 Z2377 126),Z6661,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7421,Z3425,Z3425⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5054 u56 56) u120 120),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u68 Z1859 68),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2581,Z6953,Z2581,Z2581⟩,⟨Z3645,Z7579,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7626,(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),(R Z5235 u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5755 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2633,Z6988,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),Z3881,Z7799,(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5429,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2074,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2074,Z2074⟩,⟨(R u63 Z2839 63),(R (R Z7128 u28 28) u74 74),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z628,(R Z4540 u117 117),Z628,Z628⟩,⟨(R u63 Z1557 63),Z5546,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u12 Z2261 12),Z6380,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7262,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4984 u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1757,(R (R (R Z5650 u56 56) u96 96) u120 120),Z1757,Z1757⟩,⟨(R Z2449 u107 107),(R Z6892 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,Z7459,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7700,(R u1 Z45 1)⟩,⟨Z1106,Z5258,Z1106,Z1106⟩,⟨Z1957,(R (R Z5776 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2658,Z7023,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),(R Z4204 u96 96),Z7845,(R u71 Z362 71)⟩,⟨(R Z1362 u28 28),(R (R Z5461 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2131 u107 107),Z6052,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2946 57),(R Z7159 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,Z4644,Z657,Z657⟩,⟨Z1620,(R Z5577 u117 117),Z1620,Z1620⟩,⟨Z2313,Z6476,Z2313,Z2313⟩,⟨(R u63 Z3231 63),Z7292,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5009 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5674 u107 107),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2485,Z6912,Z2485,Z2485⟩,⟨Z3550,Z7481,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z194,Z3803,(R Z7734 u28 28),Z194⟩,⟨(R u7 Z1139 7),(R Z5278 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2687 u56 56),(R Z7056 u74 74),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4387 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5488,Z1391,Z1391⟩,⟨(R (R Z2186 u74 74) u122 122),Z6188,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7195,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4926,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5604 u96 96) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,Z6576,Z2348,Z2348⟩,⟨Z3372,Z7368,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z910 90),(R Z5032 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1844 u4 4),(R (R Z5705 u56 56) u120 120),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u57 Z2512 57),Z6931,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7529 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z288,Z3859,Z7777,Z288⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z5828 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2741 u61 61),(R Z7086 u74 74),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4455 u96 96) u117 117),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1484,(R Z5513 u96 96),Z1484,Z1484⟩,⟨Z2245,Z6284,Z2245,Z2245⟩,⟨(R Z3092 u64 64),Z7240,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4963 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,(R (R Z5623 u96 96) u107 107),Z1736,Z1736⟩,⟨(R u126 Z2386 126),Z6680,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z7436,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z977 20),Z5214,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u68 Z1863 68),(R Z5728 u117 117),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2586,Z6965,Z2586,Z2586⟩,⟨Z3656,(R Z7591 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨Z1032,Z5220,Z1032,Z1032⟩,⟨Z1885,(R (R Z5735 u56 56) u120 120),Z1885,Z1885⟩,⟨(R Z2607 u122 122),Z6973,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z293,Z3864,Z7782,Z293⟩,⟨(R u20 Z1199 20),(R Z5418 u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2052,Z5838,Z2052,Z2052⟩,⟨(R u62 Z2780 62),(R Z7105 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z4463 u96 96),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R Z1496 u94 94),(R (R (R Z5518 u56 56) u96 96) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2250,Z6304,Z2250,Z2250⟩,⟨Z3106,Z7245,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z765 12),(R Z4970 u107 107),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1743,(R Z5630 u96 96),Z1743,Z1743⟩,⟨(R u126 Z2394 126),Z6696,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,Z7441,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7656,(R u65 Z30 65)⟩,⟨Z1078,(R Z5240 u96 96),Z1078,Z1078⟩,⟨Z1925,Z5761,Z1925,Z1925⟩,⟨Z2643,Z7004,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),Z3886,Z7813,(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5435 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),Z5898,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7140 u74 74),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z641,Z4584,Z641,Z641⟩,⟨Z1590,(R Z5552 u107 107),Z1590,Z1590⟩,⟨Z2285,Z6416,Z2285,Z2285⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7274,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z811,(R Z4989 u96 96),Z811,Z811⟩,⟨Z1762,(R Z5659 u117 117),Z1762,Z1762⟩,⟨Z2454,(R Z6897 u74 74),Z2454,Z2454⟩,⟨Z3510,Z7468,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7713,(R u65 Z68 65)⟩,⟨Z1118,(R Z5264 u117 117),Z1118,Z1118⟩,⟨Z1969,(R (R Z5786 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2663,Z7032,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4241 u56 56) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1369,(R (R Z5470 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2147,Z6080,Z2147,Z2147⟩,⟨(R u121 Z2956 121),(R Z7167 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z676,Z4665,Z676,Z676⟩,⟨Z1659,(R Z5587 u96 96),Z1659,Z1659⟩,⟨(R Z2321 u61 61),Z6500,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),Z7302,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5683 u117 117),Z1818,Z1818⟩,⟨Z2498,Z6919,Z2498,Z2498⟩,⟨Z3577,Z7486,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R Z7742 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7064 u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4408 u117 117),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1449,(R Z5495 u117 117),Z1449,Z1449⟩,⟨Z2198,Z6224,Z2198,Z2198⟩,⟨(R u57 Z3022 57),Z7200,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4931,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5610 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),Z6600,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,Z7407,Z3380,Z3380⟩⟩,⟨⟨(R u20 Z926 20),(R Z5038 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1852,(R Z5713 u117 117),Z1852,Z1852⟩,⟨(R u121 Z2541 121),Z6939,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7538,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,Z7601,(R u1 Z13 1)⟩,⟨Z1046,Z5225,Z1046,Z1046⟩,⟨Z1895,Z5741,Z1895,Z1895⟩,⟨(R Z2612 u122 122),Z6977,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z298,Z3874,Z7789,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5422 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2056 u56 56),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 Z2792 62),(R Z7120 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z609,Z4491,Z609,Z609⟩,⟨(R u62 Z1509 62),Z5535,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2254,Z6328,Z2254,Z2254⟩,⟨Z3117,(R Z7253 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4976 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1750,(R (R (R Z5635 u56 56) u96 96) u120 120),Z1750,Z1750⟩,⟨(R u63 Z2407 63),(R Z6885 u74 74),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3454,(R Z7449 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3739,(R Z7689 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1098,(R Z5245 u96 96),Z1098,Z1098⟩,⟨Z1931,(R (R Z5765 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2648,Z7016,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z336 7),(R Z4072 u96 96),Z7825,(R u7 Z336 7)⟩,⟨(R u90 Z1316 90),(R (R Z5439 u96 96) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2095 57),Z5930,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),(R Z7144 u74 74),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z649,(R (R (R Z4611 u56 56) u107 107) u120 120),Z649,Z649⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5562 u117 117),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6440,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3201 126),Z7281,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4999 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5664,Z1773,Z1773⟩,⟨Z2463,Z6904,Z2463,Z2463⟩,⟨Z3524,Z7473,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,Z7724,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),Z5269,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1974,(R (R Z5792 u107 107) u117 117),Z1974,Z1974⟩,⟨Z2668,(R Z7037 u74 74),Z2668,Z2668⟩⟩,⟨⟨Z387,Z4328,Z387,Z387⟩,⟨Z1374,(R (R Z5477 u107 107) u117 117),Z1374,Z1374⟩,⟨Z2159,(R Z6112 u74 74),Z2159,Z2159⟩,⟨(R u121 Z2960 121),Z7173,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z687,(R (R (R Z4711 u56 56) u117 117) u120 120),Z687,Z687⟩,⟨(R u1 Z1672 1),(R Z5591 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,Z6512,Z2334,Z2334⟩,⟨Z3326,Z7335,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z877 20),(R Z5022 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1823,(R (R Z5690 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2502,Z6923,Z2502,Z2502⟩,⟨Z3594,Z7492,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z247,Z3833,(R Z7753 u28 28),Z247⟩,⟨(R u71 Z1163 71),Z5290,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z5819 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2722,(R Z7073 u74 74),Z2722,Z2722⟩⟩,⟨⟨(R u12 Z500 12),(R Z4429 u96 96),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1459,(R (R Z5500 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨(R u57 Z3032 57),(R Z7217 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R (R (R Z5614 u56 56) u96 96) u120 120),Z1723,Z1723⟩,⟨(R u62 Z2367 62),Z6644,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z7414,Z3386,Z3386⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5047 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1856,(R Z5718 u107 107),Z1856,Z1856⟩,⟨Z2560,Z6943,Z2560,Z2560⟩,⟨Z3641,Z7559,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7613,(R u1 Z17 1)⟩,⟨Z1054,(R Z5231 u117 117),Z1054,Z1054⟩,⟨Z1902,(R (R Z5750 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2623,Z6983,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),Z3878,Z7794,(R u71 Z318 71)⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨Z2067,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2067,Z2067⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7124 u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z623,Z4523,Z623,Z623⟩,⟨(R u62 Z1520 62),Z5543,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2258 12),Z6356,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3121 u122 122),Z7259,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z788,(R Z4981 u96 96),Z788,Z788⟩,⟨Z1754,(R Z5645 u96 96),Z1754,Z1754⟩,⟨Z2429,(R Z6889 u74 74),Z2429,Z2429⟩,⟨Z3469,Z7456,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,Z7697,(R u1 Z42 1)⟩,⟨Z1102,Z5251,Z1102,Z1102⟩,⟨Z1951,(R (R Z5771 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2655,Z7020,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4112 u56 56) u120 120),Z7839,(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5456,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z6040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z7155 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,(R Z4635 u117 117),Z653,Z653⟩,⟨Z1608,Z5570,Z1608,Z1608⟩,⟨Z2304,Z6464,Z2304,Z2304⟩,⟨(R u63 Z3228 63),Z7287,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u1 Z830 1),Z5005,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,(R (R Z5669 u56 56) u120 120),Z1791,Z1791⟩,⟨(R Z2478 u64 64),Z6909,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,Z7477,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3789,Z7730,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5273 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2681 20),(R Z7048 u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4356 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5482,Z1384,Z1384⟩,⟨Z2164,Z6172,Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u122 122),Z7184,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4923,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1678 1),(R (R Z5599 u96 96) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2344,Z6524,Z2344,Z2344⟩,⟨Z3337,Z7342,Z3337,Z3337⟩⟩,⟨⟨(R u90 Z907 90),(R Z5027 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1830,(R (R Z5699 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2506,Z6927,Z2506,Z2506⟩,⟨Z3611,Z7513,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z270,Z3841,Z7771,Z270⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z5824 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2735,(R Z7077 u74 74),Z2735,Z2735⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4440 u96 96),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1470 u61 61),(R Z5510 u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2242,Z6268,Z2242,Z2242⟩,⟨(R u121 Z3048 121),Z7224,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4956,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1732,(R (R Z5619 u96 96) u107 107),Z1732,Z1732⟩,⟨(R u126 Z2380 126),Z6664,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z7428,Z3427,Z3427⟩⟩,⟨⟨(R Z969 u67 67),Z5208,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u68 Z1860 68),(R Z5723 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,Z6955,Z2582,Z2582⟩,⟨Z3647,(R Z7588 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7627,(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),(R Z5236 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5756 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2634,(R Z6992 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z324 71),Z3882,Z7801,(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5431 u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2077 u120 120),(R (R Z5866 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 Z2840 63),(R (R Z7132 u28 28) u74 74),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z629,(R (R Z4541 u56 56) u120 120),Z629,Z629⟩,⟨(R u63 Z1560 63),(R Z5547 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u12 Z2262 12),Z6384,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u62 Z3189 62),Z7263,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4985 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1758,Z5653,Z1758,Z1758⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6893 u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3503,Z7462,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,Z7701,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R Z5259 u107 107),Z1108,Z1108⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨Z2659,Z7024,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),Z4215,Z7846,(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),Z5465,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z7163 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R Z4659 u117 117),Z663,Z663⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5578 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),Z6480,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7295,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),Z5010,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u67 67),(R (R Z5676 u107 107) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2487,Z6913,Z2487,Z2487⟩,⟨Z3551,Z7482,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R Z7736 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5279 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2694,(R Z7059 u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z428 65),Z4391,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5489,Z1393,Z1393⟩,⟨(R (R Z2187 u74 74) u122 122),Z6192,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3018,Z7196,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z710 7),Z4927,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5605 u56 56) u96 96) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),Z6580,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,Z7392,Z3373,Z3373⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5033 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R Z5708 u107 107),Z1846,Z1846⟩,⟨(R u57 Z2515 57),Z6934,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,Z7531,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z289,Z3860,Z7778,Z289⟩,⟨Z1177,(R (R Z5304 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2024,(R (R Z5829 u56 56) u120 120),Z2024,Z2024⟩,⟨(R Z2744 u61 61),(R Z7091 u74 74),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4456 u96 96) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1485,(R Z5514 u96 96),Z1485,Z1485⟩,⟨(R u12 Z2246 12),Z6288,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7241,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,(R Z5625 u96 96),Z1738,Z1738⟩,⟨(R u126 Z2388 126),Z6685,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7437,Z3441,Z3441⟩⟩,⟨⟨(R u20 Z983 20),Z5215,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u68 Z1864 68),(R (R Z5729 u56 56) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2590,Z6967,Z2590,Z2590⟩,⟨Z3658,(R Z7592 u28 28),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7597,(R u1 Z6 1)⟩,⟨Z1038,(R Z5222 u96 96),Z1038,Z1038⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨(R Z2608 u122 122),Z6974,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z294,Z3866,Z7783,Z294⟩,⟨(R Z1206 u56 56),Z5419,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2053 u56 56),(R (R Z5840 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z2781 62),(R Z7112 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),Z4471,(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨(R Z1497 u94 94),(R Z5519 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u12 Z2251 12),Z6308,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3107,Z7246,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z770 12),Z4971,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1744,(R Z5632 u96 96),Z1744,Z1744⟩,⟨Z2401,Z6708,Z2401,Z2401⟩,⟨Z3449,Z7442,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7674,(R u65 Z31 65)⟩,⟨Z1079,(R Z5241 u96 96),Z1079,Z1079⟩,⟨Z1926,Z5762,Z1926,Z1926⟩,⟨Z2644,Z7005,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z332 71),Z4063,Z7819,(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5436 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5906,Z2083,Z2083⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7141 u74 74),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z644,(R Z4595 u107 107),Z644,Z644⟩,⟨Z1591,(R Z5557 u107 107),Z1591,Z1591⟩,⟨(R (R Z2290 u76 76) u107 107),Z6424,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3195 126),Z7276,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4995,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R (R Z5660 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2458,(R Z6898 u74 74),Z2458,Z2458⟩,⟨Z3512,Z7469,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,Z7714,(R u65 Z71 65)⟩,⟨Z1121,(R (R Z5265 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1971,(R Z5789 u107 107),Z1971,Z1971⟩,⟨Z2664,Z7033,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4244 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,(R Z5473 u107 107),Z1370,Z1370⟩,⟨Z2151,Z6092,Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R Z7168 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z677,(R (R Z4681 u56 56) u120 120),Z677,Z677⟩,⟨(R u1 Z1663 1),(R Z5588 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2323,Z6504,Z2323,Z2323⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7303,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5017 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R Z5684 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2499,Z6920,Z2499,Z2499⟩,⟨Z3579,Z7487,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R Z7745 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5286,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7069 u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4411 u56 56) u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1450,(R (R Z5496 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2200,Z6232,Z2200,Z2200⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7201,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4932,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5611 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),Z6608,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,Z7409,Z3382,Z3382⟩⟩,⟨⟨Z943,(R (R Z5039 u56 56) u120 120),Z943,Z943⟩,⟨(R u68 Z1853 68),(R (R Z5714 u56 56) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2542 121),Z6940,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7542,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7602,(R u1 Z14 1)⟩,⟨Z1047,(R Z5226 u107 107),Z1047,Z1047⟩,⟨Z1897,(R (R Z5744 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2613,Z6978,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3875,Z7791,(R u7 Z304 7)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5423,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2057,(R Z5848 u117 117),Z2057,Z2057⟩,⟨(R u126 Z2815 126),(R Z7121 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z615,(R (R Z4501 u56 56) u120 120),Z615,Z615⟩,⟨(R u62 Z1510 62),(R Z5538 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2255 12),Z6332,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3118 u122 122),(R Z7255 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z776 12),Z4977,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1751,(R (R (R Z5640 u56 56) u96 96) u120 120),Z1751,Z1751⟩,⟨(R u63 Z2413 63),(R Z6886 u74 74),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3455,(R Z7451 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R Z7693 u28 28),Z35⟩,⟨Z1099,Z5247,Z1099,Z1099⟩,⟨Z1937,Z5766,Z1937,Z1937⟩,⟨Z2649,Z7017,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z337 7),Z4079,Z7826,(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5440 u56 56) u96 96) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2105,Z5942,Z2105,Z2105⟩,⟨(R u57 Z2936 57),(R Z7147 u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z650,Z4623,Z650,Z650⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5563 u56 56) u120 120),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2295,Z6448,Z2295,Z2295⟩,⟨(R u126 Z3202 126),Z7283,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z825 1),Z5002,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z5665,Z1787,Z1787⟩,⟨Z2472,Z6905,Z2472,Z2472⟩,⟨Z3525,Z7474,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3782,Z7727,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1975,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1975,Z1975⟩,⟨Z2669,(R Z7038 u74 74),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z4331,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R (R Z5478 u56 56) u107 107) u120 120),Z1375,Z1375⟩,⟨Z2161,(R Z6116 u74 74),Z2161,Z2161⟩,⟨(R u121 Z2961 121),Z7176,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u1 Z1674 1),(R (R Z5594 u96 96) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2336,Z6516,Z2336,Z2336⟩,⟨Z3327,Z7336,Z3327,Z3327⟩⟩,⟨⟨(R u90 Z895 90),(R Z5023 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1824,Z5691,Z1824,Z1824⟩,⟨Z2503,Z6924,Z2503,Z2503⟩,⟨Z3596,Z7503,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z267,Z3835,(R Z7761 u28 28),Z267⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R (R Z5820 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2723,(R Z7074 u74 74),Z2723,Z2723⟩⟩,⟨⟨(R u12 Z503 12),(R Z4431 u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1461,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1461,Z1461⟩,⟨Z2210,Z6248,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z7218,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4952,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5615 u96 96),Z1724,Z1724⟩,⟨(R u62 Z2368 62),Z6652,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,Z7418,Z3388,Z3388⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5048 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1857 68),(R Z5719 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2566,Z6944,Z2566,Z2566⟩,⟨Z3642,(R Z7568 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7623,(R u1 Z18 1)⟩,⟨Z1070,(R (R Z5232 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1908,(R Z5753 u107 107),Z1908,Z1908⟩,⟨Z2629,Z6985,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z3879,Z7796,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5427 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z5858 u117 117),Z2069,Z2069⟩,⟨Z2825,(R Z7126 u74 74),Z2825,Z2825⟩⟩,⟨⟨Z625,Z4524,Z625,Z625⟩,⟨Z1553,Z5544,Z1553,Z1553⟩,⟨Z2259,Z6360,Z2259,Z2259⟩,⟨(R Z3123 u122 122),Z7260,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z799,(R (R Z4982 u96 96) u107 107),Z799,Z799⟩,⟨Z1755,(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),Z1755,Z1755⟩,⟨Z2431,(R Z6890 u74 74),Z2431,Z2431⟩,⟨Z3472,Z7457,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7698,(R u1 Z43 1)⟩,⟨Z1103,(R Z5254 u117 117),Z1103,Z1103⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨Z2656,Z7021,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z4195,Z7843,(R u7 Z344 7)⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6044,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),(R Z7157 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z654,(R Z4636 u117 117),Z654,Z654⟩,⟨Z1609,(R (R Z5574 u56 56) u120 120),Z1609,Z1609⟩,⟨Z2306,Z6468,Z2306,Z2306⟩,⟨(R u63 Z3229 63),Z7288,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5670,Z1794,Z1794⟩,⟨(R Z2480 u64 64),Z6910,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,Z7479,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3799,Z7732,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u20 Z2682 20),(R Z7050 u74 74),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4372 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1387,Z5483,Z1387,Z1387⟩,⟨(R Z2183 u122 122),Z6176,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7191,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4924 u96 96),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5600 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2345,Z6532,Z2345,Z2345⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨(R u90 Z908 90),Z5029,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1832,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1832,Z1832⟩,⟨Z2507,Z6928,Z2507,Z2507⟩,⟨Z3613,Z7518,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z271,Z3854,Z7772,Z271⟩,⟨(R u71 Z1172 71),(R Z5299 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R (R Z5825 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2738,(R Z7078 u74 74),Z2738,Z2738⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4443 u96 96),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1471 u61 61),(R Z5511 u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨(R u121 Z3059 121),Z7225,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R (R (R Z5621 u96 96) u107 107) u117 117),Z1734,Z1734⟩,⟨(R u126 Z2382 126),Z6672,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7429,Z3428,Z3428⟩⟩,⟨⟨(R u20 Z971 20),(R Z5209 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1861,Z5725,Z1861,Z1861⟩,⟨Z2584,(R Z6961 u28 28),Z2584,Z2584⟩,⟨Z3649,(R Z7589 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),(R Z5237 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1922 u117 117),(R (R Z5757 u107 107) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2635,Z7001,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z325 71),Z3883,Z7808,(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5432 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2079 u120 120),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 Z2842 63),(R Z7137 u74 74),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z631,(R (R Z4543 u56 56) u120 120),Z631,Z631⟩,⟨(R u63 Z1566 63),(R (R Z5548 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2279,Z6400,Z2279,Z2279⟩,⟨(R u62 Z3191 62),Z7264,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z808 u96 96),(R Z4986 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1759,Z5655,Z1759,Z1759⟩,⟨(R Z2451 u127 127),(R Z6894 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,Z7463,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3760,Z7702,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1109,Z5260,Z1109,Z1109⟩,⟨Z1962,(R (R Z5780 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2660,Z7025,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z364 71),(R Z4219 u107 107),Z7848,(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5466,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2138,Z6057,Z2138,Z2138⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7164 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z666,(R Z4660 u117 117),Z666,Z666⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2318 u61 61),Z6484,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7298,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z5013,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R (R Z5677 u56 56) u107 107) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2489,Z6915,Z2489,Z2489⟩,⟨Z3572,Z7483,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R Z7737 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5805 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2695,(R Z7060 u74 74),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z430 65),Z4392,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R (R Z5491 u56 56) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6200,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7197,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4928 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5606 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z6584,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z7393,Z3375,Z3375⟩⟩,⟨⟨Z917,Z5034,Z917,Z917⟩,⟨(R u68 Z1848 68),Z5709,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2516 57),Z6935,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3617,Z7534,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z290,Z3861,Z7779,Z290⟩,⟨Z1182,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1182,Z1182⟩,⟨Z2030,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2030,Z2030⟩,⟨(R Z2745 u61 61),(R Z7096 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4459 u56 56) u96 96) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1487,(R Z5515 u96 96),Z1487,Z1487⟩,⟨Z2247,Z6292,Z2247,Z2247⟩,⟨(R (R Z3094 u28 28) u64 64),Z7242,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4966 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R Z5626 u96 96),Z1739,Z1739⟩,⟨(R u126 Z2390 126),Z6688,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7438,Z3443,Z3443⟩⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z5216,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1865,Z5730,Z1865,Z1865⟩,⟨Z2596,Z6968,Z2596,Z2596⟩,⟨Z3663,(R Z7593 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7598,(R u1 Z7 1)⟩,⟨Z1041,Z5223,Z1041,Z1041⟩,⟨Z1893,(R Z5739 u117 117),Z1893,Z1893⟩,⟨(R Z2610 u122 122),Z6975,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z295,Z3868,Z7787,Z295⟩,⟨(R (R Z1229 u84 84) u96 96),Z5420,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2054 u56 56),Z5841,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 Z2789 62),(R (R Z7118 u28 28) u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z4475,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R Z1498 u94 94),(R (R Z5529 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u12 Z2252 12),Z6316,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3115,Z7247,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z771 12),Z4972,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1746,(R Z5633 u96 96),Z1746,Z1746⟩,⟨Z2402,Z6712,Z2402,Z2402⟩,⟨Z3451,(R Z7444 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7683,(R u65 Z32 65)⟩,⟨Z1082,(R Z5242 u96 96),Z1082,Z1082⟩,⟨Z1928,Z5763,Z1928,Z1928⟩,⟨Z2645,Z7007,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4067,Z7822,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1279 121),(R Z5437 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5910,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7142 u74 74),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z646,(R Z4599 u107 107),Z646,Z646⟩,⟨(R Z1600 u96 96),Z5559,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6428,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3197 126),Z7278,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4996,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z5661,Z1764,Z1764⟩,⟨Z2459,(R Z6899 u74 74),Z2459,Z2459⟩,⟨Z3519,Z7470,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,Z7715,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5266,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1972,(R Z5790 u107 107),Z1972,Z1972⟩,⟨Z2665,Z7035,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),Z4316,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R Z5474 u107 107),Z1372,Z1372⟩,⟨Z2154,Z6100,Z2154,Z2154⟩,⟨(R u121 Z2958 121),(R Z7169 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z680,(R (R Z4683 u56 56) u120 120),Z680,Z680⟩,⟨(R u1 Z1666 1),(R (R Z5589 u96 96) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2325,Z6508,Z2325,Z2325⟩,⟨Z3319,Z7304,Z3319,Z3319⟩⟩,⟨⟨Z859,(R (R Z5018 u56 56) u120 120),Z859,Z859⟩,⟨Z1820,Z5685,Z1820,Z1820⟩,⟨Z2500,Z6921,Z2500,Z2500⟩,⟨Z3589,Z7488,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R Z7749 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5288 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z5817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7070 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4412 u56 56) u120 120),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1455,Z5497,Z1455,Z1455⟩,⟨Z2206,Z6236,Z2206,Z2206⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7206,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4933 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5612 u96 96),Z1712,Z1712⟩,⟨(R u62 Z2364 62),Z6632,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩,⟨⟨Z958,Z5040,Z958,Z958⟩,⟨(R u68 Z1854 68),Z5715,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2547 121),Z6941,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7548,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,Z7603,(R u1 Z15 1)⟩,⟨Z1049,Z5227,Z1049,Z1049⟩,⟨Z1898,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1898,Z1898⟩,⟨Z2619,Z6979,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z316 7),Z3876,Z7792,(R u7 Z316 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5424,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2058,(R (R Z5850 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u126 Z2816 126),(R Z7122 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z620,(R (R Z4503 u56 56) u120 120),Z620,Z620⟩,⟨(R u62 Z1515 62),(R (R Z5539 u56 56) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2256,Z6340,Z2256,Z2256⟩,⟨(R Z3119 u122 122),Z7257,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4979 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1752,(R Z5641 u96 96),Z1752,Z1752⟩,⟨(R u63 Z2415 63),(R Z6887 u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3456,Z7453,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R Z7695 u28 28),(R u1 Z40 1)⟩,⟨Z1100,Z5248,Z1100,Z1100⟩,⟨Z1942,Z5769,Z1942,Z1942⟩,⟨Z2651,Z7018,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),Z4091,Z7828,(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5441 u96 96),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),(R Z6029 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2937 57),(R Z7152 u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z651,Z4624,Z651,Z651⟩,⟨(R (R Z1604 u96 96) u127 127),Z5566,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2297,Z6452,Z2297,Z2297⟩,⟨(R u126 Z3207 126),Z7284,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5003 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z5667,Z1788,Z1788⟩,⟨(R Z2475 u64 64),Z6906,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,Z7475,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3783,Z7728,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R Z1128 u94 94),Z5271,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1976,(R Z5794 u107 107),Z1976,Z1976⟩,⟨(R u20 Z2670 20),(R Z7042 u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u1 Z392 1),Z4339,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R Z5479 u107 107),Z1376,Z1376⟩,⟨Z2162,(R Z6128 u74 74),Z2162,Z2162⟩,⟨(R u121 Z2962 121),Z7177,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4723 u56 56) u120 120),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u1 Z1675 1),(R (R (R Z5595 u56 56) u96 96) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2339,Z6520,Z2339,Z2339⟩,⟨Z3328,Z7337,Z3328,Z3328⟩⟩,⟨⟨Z897,(R (R Z5025 u107 107) u117 117),Z897,Z897⟩,⟨Z1826,(R (R Z5695 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2504,Z6925,Z2504,Z2504⟩,⟨Z3609,Z7508,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z268,Z3837,(R Z7763 u28 28),Z268⟩,⟨(R u71 Z1167 71),(R Z5294 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z5821,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2729,(R Z7075 u74 74),Z2729,Z2729⟩⟩,⟨⟨Z519,(R (R Z4435 u96 96) u107 107),Z519,Z519⟩,⟨Z1464,(R (R Z5506 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2212,Z6252,Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z7222,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4953 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R (R Z5617 u96 96) u107 107),Z1726,Z1726⟩,⟨Z2370,Z6656,Z2370,Z2370⟩,⟨Z3390,Z7420,Z3390,Z3390⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1858,(R (R Z5721 u107 107) u117 117),Z1858,Z1858⟩,⟨Z2576,Z6950,Z2576,Z2576⟩,⟨Z3644,(R Z7578 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7625,(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),Z5233,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1919,(R Z5754 u107 107),Z1919,Z1919⟩,⟨Z2632,Z6986,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3880,Z7798,(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),(R (R Z5428 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,(R (R Z5860 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u63 Z2836 63),(R Z7127 u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z626,Z4527,Z626,Z626⟩,⟨Z1554,Z5545,Z1554,Z1554⟩,⟨(R u12 Z2260 12),Z6368,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7261,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4983 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1756,(R (R Z5648 u96 96) u117 117),Z1756,Z1756⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6891 u28 28) u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3500,Z7458,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,Z7699,(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5255 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1956,(R Z5775 u117 117),Z1956,Z1956⟩,⟨Z2657,Z7022,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4197,Z7844,(R u71 (R u68 Z361 68) 71)⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z6048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R Z7158 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z656,(R (R Z4639 u56 56) u120 120),Z656,Z656⟩,⟨Z1614,Z5575,Z1614,Z1614⟩,⟨Z2310,Z6472,Z2310,Z2310⟩,⟨(R u63 Z3230 63),Z7289,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5008 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z5673 u107 107),Z1797,Z1797⟩,⟨Z2484,Z6911,Z2484,Z2484⟩,⟨Z3547,Z7480,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3801,(R Z7733 u28 28),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5277 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5800 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2686 20),(R Z7051 u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4380,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R (R Z5485 u56 56) u120 120),Z1389,Z1389⟩,⟨(R (R Z2185 u74 74) u122 122),Z6184,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7193,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z705,Z4925,Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5601 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2346,(R Z6533 u28 28),Z2346,Z2346⟩,⟨Z3341,(R Z7354 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z909,Z5030,Z909,Z909⟩,⟨Z1835,(R Z5703 u117 117),Z1835,Z1835⟩,⟨(R u57 Z2509 57),Z6929,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7522 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z287,Z3858,Z7774,Z287⟩,⟨(R u71 Z1174 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z5826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2740 u61 61),(R Z7080 u74 74),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4447 u96 96),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R Z1472 u61 61),(R (R Z5512 u96 96) u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2244,Z6276,Z2244,Z2244⟩,⟨Z3071,Z7239,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z745 71),Z4960,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),Z1735,Z1735⟩,⟨(R u126 Z2384 126),Z6676,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,Z7435,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z974 20),Z5211,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u68 Z1862 68),Z5726,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2585,Z6962,Z2585,Z2585⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7634,(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5238 u96 96) u107 107),Z1076,Z1076⟩,⟨(R Z1923 u117 117),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2637,Z7002,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z326 71),Z3884,Z7810,(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5433 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2080 u120 120),Z5878,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2848 u56 56),(R Z7138 u74 74),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z632,Z4548,Z632,Z632⟩,⟨(R u63 Z1568 63),Z5549,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2280,Z6404,Z2280,Z2280⟩,⟨(R u62 Z3192 62),Z7266,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4987 u96 96) u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1760,Z5656,Z1760,Z1760⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6895 u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3508,Z7464,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,Z7703,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1112,Z5261,Z1112,Z1112⟩,⟨Z1963,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1963,Z1963⟩,⟨Z2661,Z7026,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4223,Z7849,(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1365 u28 28),Z5467,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2141,Z6060,Z2141,Z2141⟩,⟨(R u121 Z2954 121),(R Z7165 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z667,(R (R Z4663 u56 56) u120 120),Z667,Z667⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5582 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),Z6492,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7299,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5678 u107 107),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2490,Z6916,Z2490,Z2490⟩,⟨Z3574,Z7484,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,(R Z7738 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2700,(R Z7061 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z431 65),Z4393,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5492,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2194,Z6208,Z2194,Z2194⟩,⟨(R u57 Z3020 57),Z7198,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4929,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5608 u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),Z6592,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z7398,Z3376,Z3376⟩⟩,⟨⟨(R u20 Z919 20),Z5036,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1849,Z5710,Z1849,Z1849⟩,⟨(R u57 Z2518 57),Z6937,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,Z7535,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z291,Z3862,Z7780,Z291⟩,⟨(R u20 Z1187 20),(R Z5308 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2031,(R Z5833 u117 117),Z2031,Z2031⟩,⟨Z2772,(R (R Z7097 u28 28) u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z4460 u56 56) u96 96) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1490,(R Z5516 u96 96),Z1490,Z1490⟩,⟨Z2248,Z6296,Z2248,Z2248⟩,⟨(R (R Z3097 u28 28) u64 64),Z7243,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4968,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R (R Z5628 u96 96) u117 117),Z1740,Z1740⟩,⟨(R u126 Z2391 126),Z6689,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7439,Z3445,Z3445⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5218 u117 117),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1871,Z5732,Z1871,Z1871⟩,⟨Z2602,Z6969,Z2602,Z2602⟩,⟨Z3670,(R Z7594 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34577 ok34577)
