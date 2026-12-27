import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28737 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 8634040082585348653084) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1499191) (lf 8855464081656258527296) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 7010483400919983849484) (lf 14832853205) (lf 14832853205)) (lf 3490125)) (node (node (lf 663561) (lf 1035947767908483112) (lf 663561) (lf 663561)) (node (lf 106115221553312) (lf 8634112166567665778764) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307766132933) (lf 828753600967917590) (lf 130307766132933) (lf 130307766132933)) (lf 3391869)) (node (node (lf 10671579287) (lf 8855491092258906521644) (lf 10671579287) (lf 10671579287)) (node (lf 129207314784459) (lf 891797396467007514) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057856689) (lf 1044928583178731558) (lf 132507057856689) (lf 132507057856689)) (lf 1080963975187660854)) (node (node (lf 102815948431523) (lf 8412580091001303466042) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586627) (lf 828753600028393480) (lf 6107586627) (lf 6107586627)) (lf 3318163) (lf 1080983766396960858))) (node (node (node (lf 1409359877) (lf 94562832187432) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 981901273039798344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321375) (lf 891813890684928012) (lf 15101321375) (lf 15101321375)) (lf 3318163)) (node (node (lf 1237015) (lf 8264961094718503436332) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 828755800259641370) (lf 128108608413863) (lf 128108608413863)) (lf 1008892087766876188)) (node (node (lf 1335331) (lf 954863182198407222) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 5534653800828964536328) (lf 114912724082885) (lf 114912724082885)) (node (lf 13651122103079349665842) (lf 7453376409769309945894) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 981890280943468608)) (node (node (lf 1351106279510409228) (lf 9150503897146556252218) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531287650685190164) (lf 882806691161735176) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3326231) (lf 1080990363735162982))) (node (node (node (lf 1188989886728839172) (lf 105557948629032) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1414164371814563866) (lf 1035947767908483144) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321377) (lf 765699900402040852) (lf 15101321377) (lf 15101321377)) (lf 3457383)) (node (node (lf 50029725442067) (lf 981879282807144492) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276495052932) (lf 8855491115348650704982) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 7305658338692754096160) (lf 1925227) (lf 1925227)) (lf 131950455947304)) (node (node (lf 55528357404707) (lf 7896161326730020814902) (lf 55528357404707) (lf 55528357404707)) (node (lf 8707854109071898132676) (lf 101164196724744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 936853188446388286) (lf 7986798647) (lf 7986798647)) (lf 128651921014856)) (node (node (lf 12819226795) (lf 918839882200711232) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 8191291192222633558024) (lf 122609976631495) (lf 122609976631495)) (lf 3359031) (lf 8486276978811053899804))) (node (node (node (lf 1302667) (lf 954875276826345512) (lf 1302667) (lf 1302667)) (node (lf 12819325111) (lf 1080992560946430024) (lf 12819325111) (lf 12819325111)) (node (lf 15369789603) (lf 107764488110100) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 18143888236557) (lf 9150539918246993887276) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035945575865442438) (lf 8634112177562782056544) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175177933) (lf 7674737335355692335136) (lf 16175177933) (lf 16175177933)) (lf 837769595577647158)) (node (node (lf 819750800901554310) (lf 8634058111277509328950) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192777) (lf 6125012661583527231496) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130793) (lf 1044946177378304068) (lf 16712130793) (lf 16712130793)) (lf 1008922874092453972)) (node (node (lf 131954281685164) (lf 8043735284817523802176) (lf 131954281685164) (lf 131954281685164)) (node (lf 1558297154224275530) (lf 909804095509004300) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506497) (lf 954848888547246108)))) (node (node (node (node (lf 1335429) (lf 8486511165991677591580) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578662) (lf 9150639008433912496192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 6494001588452941152268) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 1543675923) (lf 1053965465221333032) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 9150639015030982262860) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040516) (lf 936849887629803542) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506557)) (node (node (lf 14966579351) (lf 7896044233139708969014) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 792724801734443046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506990739632) (lf 792724801264680998) (lf 132506990739632) (lf 132506990739632)) (lf 864793392365174842)) (node (node (lf 8633859947400709554314) (lf 963872580610621498) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 8191102041038283653128) (lf 14295916739) (lf 14295916739)) (lf 3547567) (lf 1026943869671735392))) (node (node (node (lf 4630683653) (lf 1080958476085461032) (lf 4630683653) (lf 4630683653)) (node (lf 16711622839) (lf 1053958868151468104) (lf 16711622839) (lf 16711622839)) (node (lf 14967038159) (lf 7305793435686459179020) (lf 14967038159) (lf 14967038159)) (lf 3440993)) (node (node (lf 14429642899) (lf 9150404810258172526636) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 8855473099850629562452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108013067185733798) (lf 936849887898239002) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 1116978478823964700)) (node (node (lf 3422871587) (lf 1026920777310076982) (lf 3422871587) (lf 3422871587)) (node (lf 121509793849541) (lf 6124949611188743929864) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 936849888971980842) (lf 1859795) (lf 1859795)) (lf 112159246352456)) (node (node (lf 97318390243469) (lf 8412697184591615311930) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 999900281473581064) (lf 1761367) (lf 1761367)) (lf 3522845) (lf 1117021359509012586))) (node (node (node (lf 1400971) (lf 1080969471201902632) (lf 1400971) (lf 1400971)) (node (lf 105015911211163) (lf 1026943867054456904) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 891800691847462932) (lf 123709890896033) (lf 123709890896033)) (lf 3441003)) (node (node (lf 102814874558611) (lf 1053936877918814252) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687899719) (lf 8634085152666482901082) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 7231916398394055458848) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819749699509993516)) (node (node (lf 11611185315) (lf 8486457137089800208438) (lf 11611185315) (lf 11611185315)) (node (lf 8707854107422429315212) (lf 999873890375335944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130775) (lf 936856486981271620) (lf 16712130775) (lf 16712130775)) (lf 954875280248963148)) (node (node (lf 62125695672361) (lf 1008911876090298432) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711868629) (lf 127552476528648) (lf 16711868629) (lf 16711868629)) (lf 3359035) (lf 8412535038512355262492))) (node (node (node (lf 1433735) (lf 1117004865827602472) (lf 1433735) (lf 1433735)) (node (lf 1581121) (lf 8486457149184428113996) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 936856480001851412) (lf 15772442819) (lf 15772442819)) (lf 3539315)) (node (node (lf 1279039888305586188) (lf 8265123224305089069100) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120437257) (lf 9150666047623862812768) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906480301) (lf 828753601907441700) (lf 15906480301) (lf 15906480301)) (lf 918834388870463542)) (node (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573325) (lf 6493974564656153624584) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941725) (lf 1044946177512521798) (lf 1941725) (lf 1941725)) (lf 1053958870366240852)) (node (node (lf 1532083) (lf 9150539929242110165056) (lf 1532083) (lf 1532083)) (node (lf 122610379350219) (lf 76973196083212) (lf 122610379350219) (lf 122610379350219)) (lf 3227973) (lf 1026906483658915868)))) (node (node (node (node (lf 1597575) (lf 8855464061865049227292) (lf 1597575) (lf 1597575)) (node (lf 101717107859607) (lf 981896874993221704) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 1044926382410612748) (lf 14832738461) (lf 14832738461)) (lf 3424599)) (node (node (lf 12013723795) (lf 1080989262411497512) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 8855401042256591503444) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070777794724) (lf 6125039693076896153626) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 837755301926486044)) (node (node (lf 53330676293661) (lf 864791188845625398) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058124478159274122) (lf 855780694075883568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958563) (lf 936849888703545382) (lf 958563) (lf 958563)) (lf 1008908580441292858)) (node (node (lf 1417261) (lf 1035930175722291258) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1044928581165465608) (lf 14430134419) (lf 14430134419)) (lf 3195157) (lf 1117015861950873696))) (node (node (node (lf 11074117765) (lf 1035927976698888232) (lf 11074117765) (lf 11074117765)) (node (lf 16711688377) (lf 1008923970718318664) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 693636807732150292) (lf 53332689952801) (lf 53332689952801)) (lf 3391845)) (node (node (lf 12416458903) (lf 864785691287486508) (lf 12416458903) (lf 12416458903)) (node (lf 125908377182403) (lf 9150666041026793046100) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905372803303) (lf 1044942876024799258) (lf 136905372803303) (lf 136905372803303)) (lf 112159246352424)) (node (node (lf 12013838499) (lf 1116992771199664182) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871693) (lf 7231754255613330292744) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 1044943976610185258) (lf 991349) (lf 991349)) (lf 117656804573256)) (node (node (lf 1062946280693907620) (lf 9150593969139103825978) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104422856248672326) (lf 7305793433487435923464) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457321) (lf 837755296490520604))) (node (node (node (lf 95118293049477) (lf 117653516124200) (lf 95118293049477) (lf 95118293049477)) (node (lf 855786745484361882) (lf 1117015860944044104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 101166210138132) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 120409073868947) (lf 7896125292435443646508) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468229559387742274) (lf 9150621008329054142554) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 129758144315562) (lf 882806692772347936) (lf 129758144315562) (lf 129758144315562)) (lf 918828891043889196)) (node (node (lf 15369347237) (lf 8043744286519220420662) (lf 15369347237) (lf 15369347237)) (node (lf 14966989007) (lf 6124994647185017716744) (lf 14966989007) (lf 14966989007)) (node (lf 2023607) (lf 127556637884486) (lf 2023607) (lf 2023607)) (lf 1008918475777507404)) (node (node (lf 7583834161) (lf 1080969471201968192) (lf 7583834161) (lf 7583834161)) (node (lf 2040023) (lf 738667307118788620) (lf 2040023) (lf 2040023)) (lf 3506491) (lf 7527109337371195686940))) (node (node (node (lf 1695919) (lf 1080980466318344232) (lf 1695919) (lf 1695919)) (node (lf 1441187619047604256) (lf 9150548943038434689100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603345245797105732) (lf 127556636950548) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3424633)) (node (node (lf 120957017759898) (lf 8412724198492798189612) (lf 120957017759898) (lf 120957017759898)) (node (lf 50032947060803) (lf 9150666049822886068324) (lf 50032947060803) (lf 50032947060803)) (node (lf 201218077835366) (lf 7674638258362913259556) (lf 201218077835366) (lf 201218077835366)) (lf 981884783385329718)) (node (node (lf 26940786647049) (lf 9150611981338590085174) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159329751244) (lf 7453205256490795139080) (lf 123159329751244) (lf 123159329751244)) (node (lf 2015422) (lf 1044949476315889738) (lf 2015422) (lf 2015422)) (lf 981902375839809622)) (node (node (lf 12550824099) (lf 9150548936441364922432) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 828747003226963980) (lf 122610245066907) (lf 122610245066907)) (lf 3342663) (lf 1116978477548503068)))) (node (node (node (node (lf 1335443) (lf 9150620974244193681436) (lf 1335443) (lf 1335443)) (node (lf 7010591510958326464662) (lf 1053954470104891464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576312652513886294) (lf 7453277316283856453644) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3440987)) (node (node (lf 46731190509587) (lf 1117021358502264872) (lf 46731190509587) (lf 46731190509587)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 7231844337501482516506) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 954848891969896476)) (node (node (lf 15100813469) (lf 8633941017687197483062) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920104516) (lf 96764875882544) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974899) (lf 7305793449980110340134) (lf 974899) (lf 974899)) (lf 1080966174479351866)) (node (node (lf 26941055082509) (lf 7896125300132025040954) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7453277314084833198088) (lf 1744981) (lf 1744981)) (lf 3211543) (lf 1080989263955099748))) (node (node (node (lf 1237127) (lf 102259413696552) (lf 1237127) (lf 1237127)) (node (lf 34638576050203) (lf 1080981565829988424) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556703776) (lf 855768595756695572) (lf 193520556703776) (lf 193520556703776)) (lf 3539301)) (node (node (lf 1515681) (lf 9150449846254446313516) (lf 1515681) (lf 1515681)) (node (lf 125908377182341) (lf 9150593984532266614870) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957033582820) (lf 7305649331493499338784) (lf 131957033582820) (lf 131957033582820)) (lf 125353386082344)) (node (node (lf 15235080355) (lf 8412634131997808754742) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301325) (lf 675614712372822024) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 999900284157935664) (lf 8121147495) (lf 8121147495)) (lf 123154631229512)) (node (node (lf 11879702699) (lf 9150620990736868098106) (lf 11879702699) (lf 11879702699)) (node (lf 14967038151) (lf 7453376393276635529224) (lf 14967038151) (lf 14967038151)) (lf 3391789) (lf 1053928081825529884))) (node (node (node (lf 918820095354028164) (lf 126450682888232) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953575611) (lf 1117018059967332424) (lf 12953575611) (lf 12953575611)) (node (lf 6913024035) (lf 882802288551657492) (lf 6913024035) (lf 6913024035)) (lf 3457393)) (node (node (lf 8043618171440365453450) (lf 7896161321232462676012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 8486529217773582450784) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726117) (lf 101165808074784) (lf 15906726117) (lf 15906726117)) (lf 981879285827190828)) (node (node (lf 1368103) (lf 8634040096878999814198) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 7305586267904576503816) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 127557308973136) (lf 206716307161204) (lf 206716307161204)) (lf 1080976069815566412)) (node (node (lf 132504104607917) (lf 8412634137495366893632) (lf 132504104607917) (lf 132504104607917)) (node (lf 2040033) (lf 101164465160204) (lf 2040033) (lf 2040033)) (lf 3375425) (lf 8412580074508629049372))) (node (node (node (lf 401421) (lf 1053959967663112232) (lf 401421) (lf 401421)) (node (lf 106115691323553) (lf 8634085144969901506636) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425541) (lf 5903651740395191353366) (lf 128108474425541) (lf 128108474425541)) (lf 3539321)) (node (node (lf 10805829787) (lf 8855464070661142249516) (lf 10805829787) (lf 10805829787)) (node (lf 120410416455883) (lf 76973665845260) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317723713584) (lf 936849888569327652) (lf 202317723713584) (lf 202317723713584)) (lf 1026920779927552054)) (node (node (lf 58827831877675) (lf 8855491097756464660534) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 6272631650169745866760) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 1117010364661170262)) (node (node (lf 1507506) (lf 8412724209487914467392) (lf 1507506) (lf 1507506)) (node (lf 999920078253801626) (lf 6125039685380314759180) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244363) (lf 8486457122796149047324))))) (node (node (node (node (node (lf 1106053) (lf 9150548916650155622428) (lf 1106053) (lf 1106053)) (node (lf 30239992635415) (lf 9150611986836148224064) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853197) (lf 7231844329804901122060) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 401441) (lf 1053962166686400552) (lf 401441) (lf 401441)) (node (lf 4765294659) (lf 8855473095452583051340) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 828759098526138390) (lf 130307766132901) (lf 130307766132901)) (lf 3416479)) (node (node (lf 12819095707) (lf 9150638997438796218412) (lf 12819095707) (lf 12819095707)) (node (lf 129206509461699) (lf 999883787524096026) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507057660081) (lf 828759099599880230) (lf 132507057660081) (lf 132507057660081)) (lf 1080963975456096310)) (node (node (lf 129205167038635) (lf 9150449853951027707962) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107586579) (lf 7231871349203642138632) (lf 6107586579) (lf 6107586579)) (lf 3449251) (lf 1117012563415990362))) (node (node (node (lf 1409392645) (lf 954857684640038952) (lf 1409392645) (lf 1409392645)) (node (lf 9076653868811560468630) (lf 1008922871206674504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070935) (lf 936849886958714892) (lf 14967070935) (lf 14967070935)) (lf 3342687)) (node (node (lf 152835740327954) (lf 8412535047308448284716) (lf 152835740327954) (lf 152835740327954)) (node (lf 55530505183301) (lf 8855464092651374805076) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108013067185963206) (lf 828759098794573850) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 1026906486007955484)) (node (node (lf 2617548835) (lf 963870381587365942) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 5682227753418909384712) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 7674737338654227218470) (lf 2023651) (lf 2023651)) (lf 1008911878707740736)) (node (node (lf 97318390292645) (lf 9150539925943575281722) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916741) (lf 891813890416492552) (lf 14295916741) (lf 14295916741)) (lf 3162395) (lf 1117019160485757030))) (node (node (node (lf 9195012228) (lf 918839882200645672) (lf 9195012228) (lf 9195012228)) (node (lf 1414162721943142426) (lf 1053962166686400584) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025113761) (lf 101165807435796) (lf 123710025113761) (lf 123710025113761)) (lf 3539303)) (node (node (lf 50031738724379) (lf 1008900880974020652) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 9150639020528540401750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 7674593220167616217120) (lf 61030076604459) (lf 61030076604459)) (lf 131950724382760)) (node (node (lf 55528357437477) (lf 8043735279319965663286) (lf 55528357437477) (lf 55528357437477)) (node (lf 8117504253868195217548) (lf 882780298318872584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986667575) (lf 999903583229689918) (lf 7986667575) (lf 7986667575)) (lf 131950455947336)) (node (node (lf 12819226791) (lf 954868679756546112) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 1044949471886704648) (lf 135804653068487) (lf 135804653068487)) (lf 3408183) (lf 8633850931400998748188))) (node (node (node (lf 1433739) (lf 1008918473160097832) (lf 1433739) (lf 1433739)) (node (lf 12819325103) (lf 1117021358502264904) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 108863999754260) (lf 15772475619) (lf 15772475619)) (lf 3424627)) (node (node (lf 15944730714125) (lf 8412679162496524402732) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 9150621011627589025888) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 1044943975939096608) (lf 16175177901) (lf 16175177901)) (lf 864791193341919286)) (node (node (lf 1035923583015338118) (lf 9150566945342316298294) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223433) (lf 828747002958528520) (lf 6510223433) (lf 6510223433)) (node (lf 16712016057) (lf 1044949475913236548) (lf 16712016057) (lf 16712016057)) (lf 1026937272333533268)) (node (node (lf 1466419) (lf 8265096213702441074752) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 936825693675880460) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522881) (lf 963856087936204828)))) (node (node (node (node (lf 1597573) (lf 8634085118581622439964) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 9150666030031676768320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 828753600296828940) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 1812111379) (lf 1080987063388209192) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 9150666036628746534988) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040484) (lf 7674728322658879438870) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539325)) (node (node (lf 14966841503) (lf 8264979114614571089974) (lf 14966841503) (lf 14966841503)) (node (lf 8634004080183119200394) (lf 127554489851942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506990543024) (lf 882806693175001126) (lf 132506990543024) (lf 132506990543024)) (lf 102263641669690)) (node (node (lf 8633913991695816810634) (lf 981886979388538938) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916691) (lf 1044926382142177288) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 1035951068658057312))) (node (node (node (lf 9463472261) (lf 1116987273641295912) (lf 9463472261) (lf 9463472261)) (node (lf 12953526455) (lf 1080980466318344264) (lf 12953526455) (lf 12953526455)) (node (lf 14967038111) (lf 1044942875085275148) (lf 14967038111) (lf 14967038111)) (lf 3490145)) (node (node (lf 14429905047) (lf 837764093523214380) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 9150621005030519259220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 999900282681540634) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 102263909990440)) (node (node (lf 6644097059) (lf 1035927976699035702) (lf 6644097059) (lf 6644097059)) (node (lf 130305886871749) (lf 6272523563778688778248) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 999900283755282474) (lf 1859763) (lf 1859763)) (lf 112159514787912)) (node (node (lf 130304007577765) (lf 9150566947541339553850) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470487) (lf 127555697967112) (lf 52232641470487) (lf 52232641470487)) (lf 3309861) (lf 1117021359777448042))) (node (node (node (lf 1663115) (lf 1116998268757737512) (lf 1663115) (lf 1663115)) (node (lf 104466155454634) (lf 1035951066443415624) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101206689) (lf 936836688792256532) (lf 15101206689) (lf 15101206689)) (lf 3457387)) (node (node (lf 120407060603027) (lf 1080958476085690412) (lf 120407060603027) (lf 120407060603027)) (node (lf 1468220762355195970) (lf 9150593986731289870426) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 129207851638955) (lf 7305703374689027883040) (lf 129207851638955) (lf 129207851638955)) (lf 837764098019508268)) (node (node (lf 125905692565667) (lf 8634031089679745056822) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 127552475791368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130743) (lf 127556503666756) (lf 16712130743) (lf 16712130743)) (lf 954875280517398604)) (node (node (lf 4362477613) (lf 1026926274868215872) (lf 4362477613) (lf 4362477613)) (node (lf 1761493) (lf 675616911396077580) (lf 1761493) (lf 1761493)) (lf 3391803) (lf 8633895967397272535068))) (node (node (node (lf 1695879) (lf 1008922871206674472) (lf 1695879) (lf 1695879)) (node (lf 1441187619047604256) (lf 8855392030659290234956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442787) (lf 127556502716436) (lf 15772442787) (lf 15772442787)) (lf 3252619)) (node (node (lf 88521223397517) (lf 8412697176895033917484) (lf 88521223397517) (lf 88521223397517)) (node (lf 1477224663142154308) (lf 9150621013826612281444) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8855504637150434525356) (lf 1044926384021225508) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 954863185889493046)) (node (node (lf 26940786663461) (lf 8486529194683838267446) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178595533) (lf 828750301493461000) (lf 132505178595533) (lf 132505178595533)) (node (lf 1933532) (lf 1044949476047454278) (lf 1933532) (lf 1933532)) (lf 1080980467862077524)) (node (node (lf 1466531) (lf 8043744292016778559552) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 5682272791614206427148) (lf 122610379350171) (lf 122610379350171)) (lf 3211591) (lf 1035913683047874588)))) (node (node (node (node (lf 1204363) (lf 9150611967044938924060) (lf 1204363) (lf 1204363)) (node (lf 135802102669479) (lf 1008918473160097864) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265136760400524181660) (lf 7231889365801174908940) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490135)) (node (node (lf 12013756563) (lf 1117018059967332392) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 9150548947436481200212) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 6272613645666841002010) (lf 1892455) (lf 1892455)) (lf 85770967253020)) (node (node (lf 10805829789) (lf 7822284278442500816950) (lf 10805829789) (lf 10805829789)) (node (lf 1679437) (lf 909823889604427824) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 999900283486847014) (lf 958547) (lf 958547)) (lf 1026922978950807610)) (node (node (lf 26941055131685) (lf 1053944574500208698) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 828759097586614280) (lf 14698569923) (lf 14698569923)) (lf 3227925) (lf 1117015862219309152))) (node (node (node (lf 13221601413) (lf 1053942375476805672) (lf 13221601413) (lf 13221601413)) (node (lf 2039993) (lf 1026938369496236104) (lf 2039993) (lf 2039993)) (node (lf 193520556818512) (lf 747682203089190932) (lf 193520556818512) (lf 193520556818512)) (lf 3424613)) (node (node (lf 1319063) (lf 7822284272944942678060) (lf 1319063) (lf 1319063)) (node (lf 125908377247941) (lf 8265123247394833252438) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803301) (lf 1044946174559731738) (lf 136905372803301) (lf 136905372803301)) (lf 116557292929064)) (node (node (lf 15235063971) (lf 7822338321638029361206) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 7305541231908302716936) (lf 121510062301381) (lf 121510062301381)) (node (lf 958565) (lf 882806693846089776) (lf 958565) (lf 958565)) (lf 117657073008712)) (node (node (lf 1062946280693907596) (lf 8855464078357723643962) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12618104422856248672278) (lf 7674728314962298044424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522857) (lf 85766739132444))) (node (node (node (lf 112710479093893) (lf 119852807815208) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 1035953265466703944) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 891803990382395412) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 6862900449933387776138) (lf 8412634126500250615852) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118211393151171) (lf 8855491117547673960538) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062978719843958954) (lf 891813892027105312) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 918828891312324652)) (node (node (lf 125905692565637) (lf 8265105215404137693238) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 6493929528659879837704) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 108864000081990) (lf 16577781975) (lf 16577781975)) (lf 1008918476045942860)) (node (node (lf 106114751783085) (lf 1116998268757803072) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950549) (lf 747674506507747340) (lf 16711950549) (lf 16711950549)) (lf 3522875) (lf 8412553052910864777244))) (node (node (node (lf 927837191354269830) (lf 1117009263874179112) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1441187619047604256) (lf 8634058123372137234508) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603345245797105700) (lf 999913472794427412) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3449251)) (node (node (lf 990879889489084556) (lf 8634085127377715462188) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979623499) (lf 9150639029324633423974) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 1044931881579446308) (lf 1974385) (lf 1974385)) (lf 981884783653765174)) (node (node (lf 1333091880732508196) (lf 8634112154473037873206) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 131955422773452) (lf 7674566185375712411656) (lf 131955422773452) (lf 131955422773452)) (lf 16510599358) (lf 1008923973335646294)) (node (node (lf 12550824083) (lf 8412697187890150195264) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 7010456379322219577356) (lf 122610245001371) (lf 122610245001371)) (lf 3408201) (lf 8486421093999130017820)))) (node (node (node (node (lf 1597587) (lf 8855491083462813499420) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 1080976068271767624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321435) (lf 1044931879968833548) (lf 15101321435) (lf 15101321435)) (lf 3473755)) (node (node (lf 46731190509573) (lf 1117024657037197352) (lf 46731190509573) (lf 46731190509573)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238163494748198) (lf 7305631313796454940698) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954848892238331932)) (node (node (lf 123708011454621) (lf 8855301946572114755638) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920104460) (lf 114361558278224) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 7453367402570055188518) (lf 811091) (lf 811091)) (lf 1116994971498381370)) (node (node (lf 1351106279510458404) (lf 8043699252721969889338) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 46734814781461) (lf 7674638242969750470664) (lf 46734814781461) (lf 46734814781461)) (lf 3227927) (lf 1117018061242564708))) (node (node (node (lf 1368199) (lf 1026922976333217832) (lf 1368199) (lf 1368199)) (node (lf 32439015923739) (lf 1117010363385823304) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321437) (lf 882790193923571732) (lf 15101321437) (lf 15101321437)) (lf 3359079)) (node (node (lf 1515657) (lf 918828887084433452) (lf 1515657) (lf 1515657)) (node (lf 1026937276964839618) (lf 8855464093750886432854) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136355080093924) (lf 7674584212968361459744) (lf 136355080093924) (lf 136355080093924)) (lf 126452897726504)) (node (node (lf 12013887651) (lf 8486421108292781178934) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 693629111150739464) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 127555698294832) (lf 8121147479) (lf 8121147479)) (lf 125353386082376)) (node (node (lf 11879702695) (lf 8855491099955487916090) (lf 11879702695) (lf 11879702695)) (node (lf 14967038103) (lf 7674737322161552801800) (lf 14967038103) (lf 14967038103)) (lf 3440941) (lf 1080949679992406044))) (node (node (node (lf 918828891447050372) (lf 128649974579240) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953575607) (lf 1053968763756265544) (lf 12953575607) (lf 12953575607)) (node (lf 15504023779) (lf 891809487940616212) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 8265096202707324796972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 963883583311200390) (lf 8634103170363527299168) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726093) (lf 7305793446681575456800) (lf 15906726093) (lf 15906726093)) (lf 1008900883859898412)) (node (node (lf 30239321546787) (lf 8855401025763917086774) (lf 30239321546787) (lf 30239321546787)) (node (lf 53331750395977) (lf 7674521149379438624776) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161204) (lf 114361558220880) (lf 206716307161204) (lf 206716307161204)) (lf 1117004867103031372)) (node (node (lf 105564995961004) (lf 8633995066380284166208) (lf 105564995961004) (lf 105564995961004)) (node (lf 136354475983060) (lf 855760899175251980) (lf 136354475983060) (lf 136354475983060)) (lf 3408193) (lf 8486367050803601473564))) (node (node (node (lf 663565) (lf 1117010363385823272) (lf 663565) (lf 663565)) (node (lf 106115288670369) (lf 9150593979034708475980) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425509) (lf 7231844335302459260950) (lf 128108474425509) (lf 128108474425509)) (lf 3187075)) (node (node (lf 10805829783) (lf 9150611975841031946284) (lf 10805829783) (lf 10805829783)) (node (lf 129206509478091) (lf 765688910319009804) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792661942320) (lf 127555698196516) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1035927979182309430)) (node (node (lf 1342104577746755618) (lf 9150639002936354357302) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 5839167571) (lf 6493992579054663139336) (lf 5839167571) (lf 5839167571)) (lf 3195139) (lf 1008926172358901850)) (node (node (lf 12349489316) (lf 8634085138372831739968) (lf 12349489316) (lf 12349489316)) (node (lf 990912328639266970) (lf 6272613637970259607564) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293515) (lf 8634031075386093895708))))) (node (node (node (node (node (lf 1138821) (lf 8634058096983858167836) (lf 1138821) (lf 1138821)) (node (lf 34638307581975) (lf 8855473088855513284672) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 7305631306099873546252) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 663585) (lf 1117012562409111592) (lf 663585) (lf 663585)) (node (lf 5033730115) (lf 9150621000632472748108) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 7674638250666331865110) (lf 128108474179749) (lf 128108474179749)) (lf 3441021)) (node (node (lf 14966579355) (lf 9150666019036560490540) (lf 14966579355) (lf 14966579355)) (node (lf 129207314800843) (lf 792721503199559712) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789224625) (lf 7453277330577507614758) (lf 132506789224625) (lf 132506789224625)) (lf 1116992772206690358)) (node (node (lf 129205167022243) (lf 918836583665827898) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430150867) (lf 7305658325498614562824) (lf 14430150867) (lf 14430150867)) (lf 3482023) (lf 1117012563684425818))) (node (node (node (lf 4630618117) (lf 1008900880973791272) (lf 4630618117) (lf 4630618117)) (node (lf 12953526455) (lf 1026937269984591944) (lf 12953526455) (lf 12953526455)) (node (lf 14967070927) (lf 999900281742016524) (lf 14967070927) (lf 14967070927)) (lf 3375457)) (node (node (lf 152837887811602) (lf 8633895976193365557292) (lf 152837887811602) (lf 152837887811602)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185963174) (lf 1044931880908357658) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 1035913685262712860)) (node (node (lf 2885984291) (lf 981884780365283382) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 5903588682303826657288) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023635) (lf 1044943976341749798) (lf 2023635) (lf 2023635)) (lf 1116998269764829248)) (node (node (lf 97318390292621) (lf 8412679170193105797178) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832804037) (lf 909828288926007304) (lf 14832804037) (lf 14832804037)) (lf 3244315) (lf 1117019160754192486))) (node (node (node (lf 1155211) (lf 954868679756480552) (lf 1155211) (lf 1155211)) (node (lf 105015911276715) (lf 1080983764853276744) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305041) (lf 855771894291628052) (lf 15101305041) (lf 15101305041)) (lf 3359083)) (node (node (lf 1270046982634954770) (lf 1026915279751938092) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1026937276964839556) (lf 9150666042126304673878) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545429098570) (lf 1044926383752790048) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136348502523944)) (node (node (lf 55528088969221) (lf 8265096208204882935862) (lf 55528088969221) (lf 55528088969221)) (node (lf 8707800064226900869260) (lf 891787497707831304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040055) (lf 127556101013566) (lf 2040055) (lf 2040055)) (lf 136348502523976)) (node (node (lf 1450033) (lf 963875879145504832) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 936823496666382344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424567) (lf 9150359765465805717532))) (node (node (node (lf 1695883) (lf 1026932871938015272) (lf 1695883) (lf 1695883)) (node (lf 12819325087) (lf 1117024657037197384) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 114361557975060) (lf 15504007363) (lf 15504007363)) (lf 3473779)) (node (node (lf 18143888187405) (lf 8855401020266358947884) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 8855491120846208843872) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 1044949473497317408) (lf 15906676941) (lf 15906676941)) (lf 100064618414134)) (node (node (lf 1035927981061849222) (lf 8412724203990356328502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965257) (lf 6051252706886319079432) (lf 7583965257) (lf 7583965257)) (node (lf 136905708339384) (lf 1044957172494745668) (lf 136905708339384) (lf 136905708339384)) (lf 1026937272601968724)) (node (node (lf 3959873587) (lf 8634031095177303195712) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 999876089398591500) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567) (lf 981870486714122268)))) (node (node (node (node (lf 1204359) (lf 9150593952646429409308) (lf 1204359) (lf 1204359)) (node (lf 11437512780695877238806) (lf 954875276826345544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 7453232280287582666764) (lf 14832804045) (lf 14832804045)) (lf 3359063)) (node (node (lf 1812127763) (lf 1117015860944044072) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 8265105231896812109908) (lf 14161584323) (lf 14161584323)) (node (lf 1044961022799544484) (lf 1044942875756363798) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3383707)) (node (node (lf 1318945) (lf 8412553067204515938358) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456714) (lf 909820591069544490) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506722107568) (lf 891813892429758502) (lf 132506722107568) (lf 132506722107568)) (lf 102263910105146)) (node (node (lf 8633913990596238000266) (lf 1008908577555415098) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698602707) (lf 6494019600652427411464) (lf 14698602707) (lf 14698602707)) (lf 3260681) (lf 1053965467436007520))) (node (node (node (lf 11074084997) (lf 100060390408232) (lf 11074084997) (lf 11074084997)) (node (lf 136902151184567) (lf 1117009263874179144) (lf 136902151184567) (lf 136902151184567)) (node (lf 8265145767599913156766) (lf 7453376395475658784780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 8412553061706957799468) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289283) (lf 8855491114249139077204) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404901) (lf 127555698114586) (lf 132506789404901) (lf 132506789404901)) (lf 9060286504)) (node (node (lf 11208532131) (lf 1053942375476953142) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 127555698245674) (lf 1728691) (lf 1728691)) (lf 116557292929096)) (node (node (lf 130304007577741) (lf 8412724206189379584058) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 101164197462024) (lf 52232641372183) (lf 52232641372183)) (lf 3309863) (lf 1117024658043895920))) (node (node (node (lf 1155085) (lf 112155286896680) (lf 1155085) (lf 1155085)) (node (lf 104466155454618) (lf 1053965465221333064) (lf 104466155454618) (lf 104466155454618)) (node (lf 1013431976714698912) (lf 999887084514967572) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506539)) (node (node (lf 120409073885339) (lf 1116987273641525292) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468229558448218178) (lf 8486529214475047567450) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 129758144512202) (lf 1044931881311010848) (lf 129758144512202) (lf 129758144512202)) (lf 94567060275244)) (node (node (lf 15369281699) (lf 8855392018564662329398) (lf 15369281699) (lf 15369281699)) (node (lf 14027448523) (lf 5903633718300100444168) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 107764488454212) (lf 2023655) (lf 2023655)) (lf 963882479503720524)) (node (node (lf 62126769446957) (lf 1035933474257174592) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950551) (lf 693631310173995020) (lf 16711950551) (lf 16711950551)) (lf 3440955) (lf 9150404801462079504412))) (node (node (node (lf 1433759) (lf 1026937269984591912) (lf 1433759) (lf 1433759)) (node (lf 175926223028272) (lf 9150539935839179931724) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 936857579513495572) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375481)) (node (node (lf 121506840682637) (lf 8634058105779951190060) (lf 121506840682637) (lf 121506840682637)) (node (lf 1477224663142154248) (lf 8855491123045232099428) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856929895) (lf 7231889378995314442276) (lf 62129856929895) (lf 62129856929895)) (lf 963870384875814966)) (node (node (lf 22542605918217) (lf 8634103147273783115830) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353743) (lf 7231844327605877866504) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577716415) (lf 1044957172628963398) (lf 16577716415) (lf 16577716415)) (lf 1117009265149542484)) (node (node (lf 1466515) (lf 8412679173491640680512) (lf 1466515) (lf 1466515)) (node (lf 121510733373595) (lf 6125012663782550487052) (lf 121510733373595) (lf 121510733373595)) (lf 3260743) (lf 1053928081825792028)))) (node (node (node (node (lf 1335435) (lf 8634112140179386712092) (lf 1335435) (lf 1335435)) (node (lf 105015642841255) (lf 1026932871938015304) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7453250294686092181516) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 14161240211) (lf 1117019159478976552) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 8265123246295321624660) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 828750302701420570) (lf 65428391780423) (lf 65428391780423)) (lf 85771235688476)) (node (node (lf 12953329823) (lf 8265006136212335362102) (lf 12953329823) (lf 12953329823)) (node (lf 44535388921869) (lf 936845487368699952) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 127555698212902) (lf 974947) (lf 974947)) (lf 1035930178205564986)) (node (node (lf 26941055131661) (lf 1080966172667084858) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 7231916385199915925512) (lf 14698569875) (lf 14698569875)) (lf 3293461) (lf 1035953267681312868))) (node (node (node (lf 13221798021) (lf 1080963973643681832) (lf 13221798021) (lf 13221798021)) (node (lf 16711688377) (lf 1035945568885194824) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 765696601867108372) (lf 193520556818464) (lf 193520556818464)) (lf 3457381)) (node (node (lf 1515671) (lf 8412580083304722071596) (lf 1515671) (lf 1515671)) (node (lf 117111747289221) (lf 9150566962934502342742) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465828) (lf 6125057710773940551712) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 117656804573224)) (node (node (lf 11476983971) (lf 7896125297933001785398) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 7674476113383164837896) (lf 130306155323589) (lf 130306155323589)) (node (lf 958549) (lf 891813893100847152) (lf 958549) (lf 958549)) (lf 119856096297032)) (node (node (lf 1062944631225090188) (lf 9150611983537613340730) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967038163) (lf 1044942874816839688) (lf 14967038163) (lf 14967038163)) (lf 3244331) (lf 1026906483658653724))) (node (node (node (lf 112711552966797) (lf 123151745351720) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356244535) (lf 1053967664244621384) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 936839987327189012) (lf 7181492323) (lf 7181492323)) (lf 3408241)) (node (node (lf 8043492070650799079562) (lf 8633995055385167888428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007486173379) (lf 9150639022727563657306) (lf 127007486173379) (lf 127007486173379)) (node (lf 129207784521898) (lf 936849888300892192) (lf 129207784521898) (lf 129207784521898)) (lf 954857688331354156)) (node (node (lf 15369281669) (lf 8412679167994082541622) (lf 15369281669) (lf 15369281669)) (node (lf 14966972619) (lf 828744803935240200) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 936859785516154954) (lf 16577650871) (lf 16577650871)) (lf 1026932874287022156)) (node (node (lf 132503030849709) (lf 7822338327135587500096) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843413) (lf 765688905285664780) (lf 1843413) (lf 1843413)) (lf 3309887) (lf 9150422815860589019164))) (node (node (node (lf 106505) (lf 1008923970718318632) (lf 106505) (lf 106505)) (node (lf 175926222913568) (lf 9150566957436944203852) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604253569890156580) (lf 127557308121108) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473785)) (node (node (lf 120956816408716) (lf 9150593961442522431532) (lf 120956816408716) (lf 120956816408716)) (node (lf 1486237360156401730) (lf 9150666050922397696102) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 62129856716849) (lf 882806693040783396) (lf 62129856716849) (lf 62129856716849)) (lf 1008906381149601846)) (node (node (lf 1333091880732491784) (lf 8855473083357955145782) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 131956429430990) (lf 8191075019440519381000) (lf 131956429430990) (lf 131956429430990)) (lf 1818814) (lf 1008923973604081750)) (node (node (lf 12416606373) (lf 8634058116775067467840) (lf 12416606373) (lf 12416606373)) (node (lf 999920078253867210) (lf 7231817308207136849932) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457353) (lf 8633995046589074866204)))) (node (node (node (node (lf 1597603) (lf 9150638988642703196188) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925142) (lf 1117004865827602504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 855785093665898508) (lf 15101321431) (lf 15101321431)) (lf 3490139)) (node (node (lf 1243008891726479364) (lf 819749695013699628) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1613893) (lf 8634085149367948017748) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 828753601236353050) (lf 128108608643271) (lf 128108608643271)) (lf 963856091224653852)) (node (node (lf 15101075617) (lf 9150449851752004452406) (lf 15101075617) (lf 15101075617)) (node (lf 1495237412451287052) (lf 936859781019861066) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 7674728331454972461094) (lf 811059) (lf 811059)) (lf 105562176553024)) (node (node (lf 1351106279510458380) (lf 8412634134196832010298) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531287650685304900) (lf 1044931879700398088) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3277079) (lf 1053968765970890854))) (node (node (node (lf 1630343) (lf 1080966172666970152) (lf 1630343) (lf 1630343)) (node (lf 1414164371814629418) (lf 1008926169741606984) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025212113) (lf 891797393312530452) (lf 123710025212113) (lf 123710025212113)) (lf 3408231)) (node (node (lf 101165808402568) (lf 954857684640268332) (lf 101165808402568) (lf 101165808402568)) (node (lf 954875284410613892) (lf 9150611998930776129622) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880550) (lf 6494001599448057430048) (lf 136355549880550) (lf 136355549880550)) (lf 126453166161960)) (node (node (lf 15235113123) (lf 8633995060882726027318) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 720650709317615624) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 1044942877501194288) (lf 8121147447) (lf 8121147447)) (lf 125353654517832)) (node (node (lf 12819243183) (lf 9150639005135377612858) (lf 12819243183) (lf 12819243183)) (node (lf 16577650887) (lf 1044943974328483848) (lf 16577650887) (lf 16577650887)) (lf 3457325) (lf 1116978477548240924))) (node (node (node (lf 918828892453707914) (lf 131948912115752) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953575599) (lf 1080990361923141704) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 936845484885409812) (lf 15772459235) (lf 15772459235)) (lf 3539313)) (node (node (lf 1286173) (lf 8634031084182186917932) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 8855464099248444571744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 7674728328156437577760) (lf 15906726061) (lf 15906726061)) (lf 1116987274648551468)) (node (node (lf 56628540153895) (lf 9150548930943806783542) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843418185) (lf 1044917586049024008) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161204) (lf 15570763886) (lf 206716307161204) (lf 206716307161204)) (lf 963886877818667092)) (node (node (lf 131953275027628) (lf 9150503900445091135552) (lf 131953275027628) (lf 131953275027628)) (node (lf 1794139) (lf 882782497342128140) (lf 1794139) (lf 1794139)) (lf 3440961) (lf 9150449837458353291292))) (node (node (node (lf 270345) (lf 1008926169741606952) (lf 270345) (lf 270345)) (node (lf 106115624272048) (lf 8486529206778466173004) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497681061) (lf 7674566193072293806102) (lf 130307497681061) (lf 130307497681061)) (lf 3219847)) (node (node (lf 12819112095) (lf 8855473077860397006892) (lf 12819112095) (lf 12819112095)) (node (lf 120410282221763) (lf 936825696159399948) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723467824) (lf 6494019617145101828134) (lf 202317723467824) (lf 202317723467824)) (lf 1053942377423388726)) (node (node (lf 102816082665643) (lf 9150666024534118629430) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 828752500516749320) (lf 6107603027) (lf 6107603027)) (lf 3227907) (lf 1008926172627337306)) (node (node (lf 1458340) (lf 9150593972437638709312) (lf 1458340) (lf 1458340)) (node (lf 999919527894007962) (lf 6493974566855176880140) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391821) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 1204357) (lf 9150566931048665137180) (lf 1204357) (lf 1204357)) (node (lf 65424633159703) (lf 9150620994035402981440) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 7674566187574735667212) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 663601) (lf 1026943867054456872) (lf 663601) (lf 663601)) (node (lf 5033746499) (lf 8855491109851092566092) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1044931880639922198) (lf 130307497435301) (lf 130307497435301)) (lf 3473789)) (node (node (lf 12819095703) (lf 837769591081353270) (lf 12819095703) (lf 12819095703)) (node (lf 129207314768067) (lf 87968782860320) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506990739664) (lf 1044931881713664038) (lf 132506990739664) (lf 132506990739664)) (lf 1116992772475125814)) (node (node (lf 6862972516324592599178) (lf 954865381221662778) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 7674593206973476683784) (lf 14698586323) (lf 14698586323)) (lf 3514795) (lf 1026943869403299936))) (node (node (node (lf 2483200005) (lf 1026915279751708712) (lf 2483200005) (lf 2483200005)) (node (lf 1515703) (lf 1035944469373550664) (lf 1515703) (lf 1515703)) (node (lf 14967070879) (lf 127555697999884) (lf 14967070879) (lf 14967070879)) (lf 3408225)) (node (node (lf 152837888065559) (lf 8855256905078282829868) (lf 152837888065559) (lf 152837888065559)) (node (lf 55531042086981) (lf 8634112170965712289876) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 855785094605422618) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1116978478555529244)) (node (node (lf 2886000675) (lf 1008906378532159542) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 6051162634893771505672) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 1044949473899970598) (lf 2023603) (lf 2023603)) (lf 1116998270033264704)) (node (node (lf 95119232770189) (lf 9150548933142830039098) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960574963908) (lf 936849886690279432) (lf 120960574963908) (lf 120960574963908)) (lf 3375389) (lf 1080992562489983082))) (node (node (node (lf 1269899) (lf 1026926274868150312) (lf 1269899) (lf 1269899)) (node (lf 105015911276699) (lf 1117012562409111624) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304993) (lf 882793492458504212) (lf 15101304993) (lf 15101304993)) (lf 3391851)) (node (node (lf 102815008792731) (lf 1035922479140896812) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 828759099197227040) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 136348770959400)) (node (node (lf 88255274378863047984037892) (lf 8412670160794827784246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132620) (lf 936823494652624904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712130791) (lf 891820490707484740) (lf 16712130791) (lf 16712130791)) (lf 136348770959432)) (node (node (lf 35737416605737) (lf 981890277923422272) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255893) (lf 1044957168468213768) (lf 15101255893) (lf 15101255893)) (lf 3522871) (lf 819740898920677404))) (node (node (node (lf 1302663) (lf 1080976068271767592) (lf 1302663) (lf 1302663)) (node (lf 7084410014100092207262) (lf 8265096220299510841420) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007331) (lf 891820483057057812) (lf 15504007331) (lf 15504007331)) (lf 3506547)) (node (node (lf 1279039888305635340) (lf 9150548925446248644652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 44535120453641) (lf 9150639026026098540640) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 6494001601647080685604) (lf 15906676909) (lf 15906676909)) (lf 100064886849590)) (node (node (lf 1035927981531652230) (lf 8634085132875273601078) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7584096337) (lf 6125039683181291503624) (lf 7584096337) (lf 7584096337)) (node (lf 3113076) (lf 127556503060548) (lf 3113076) (lf 3113076)) (lf 1035944471588290644)) (node (node (lf 1499315) (lf 8855392024062220468288) (lf 1499315) (lf 1499315)) (node (lf 1558295504352788506) (lf 127552744226828) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178821) (lf 1008892084880998428)))) (node (node (node (node (lf 1335431) (lf 8486529180390187106332) (lf 1335431) (lf 1335431)) (node (lf 105015777091751) (lf 963882476215304264) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 8191102043237306908684) (lf 14832803997) (lf 14832803997)) (lf 3408215)) (node (node (lf 10403111059) (lf 1035953265466703912) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 8634040113371674230868) (lf 15235326147) (lf 15235326147)) (node (lf 1062975421309026468) (lf 1044949472826228758) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 819740903416971292)) (node (node (lf 6509830173) (lf 9150422830154240180278) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 101166881873968) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974965) (lf 909828290939273254) (lf 974965) (lf 974965)) (lf 954865384912748602)) (node (node (lf 8633913991695749628042) (lf 1026922976333332538) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134467) (lf 7305676339897124077576) (lf 14430134467) (lf 14430134467)) (lf 3178773) (lf 1080987064931844192))) (node (node (node (lf 13221568645) (lf 954863182198259752) (lf 13221568645) (lf 13221568645)) (node (lf 1581241) (lf 981902372551442504) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 909804097925365772) (lf 1843297) (lf 1843297)) (lf 3375461)) (node (node (lf 10805764233) (lf 9150422824656682041388) (lf 10805764233) (lf 10805764233)) (node (lf 125907840311491) (lf 9150639019429028773972) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 7674728324857902694426) (lf 136904835916005) (lf 136904835916005)) (lf 9328721960)) (node (node (lf 11476967587) (lf 1080963973643829302) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 828739306377019400) (lf 121509793849485) (lf 121509793849485)) (node (lf 135255098540210) (lf 1044942877098541098) (lf 135255098540210) (lf 135255098540210)) (lf 116557561364552)) (node (node (lf 130303739076749) (lf 8634085135074296856634) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 7305766411889671651336) (lf 65426780905495) (lf 65426780905495)) (lf 3408169) (lf 1117024658312331376))) (node (node (node (lf 42334217805837) (lf 116553870278696) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816283967642) (lf 1080987063388209224) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 936838887815544852) (lf 1859683) (lf 1859683)) (lf 3244399)) (node (node (lf 120409073901723) (lf 7822338316140471222316) (lf 120409073901723) (lf 120409073901723)) (node (lf 1468229559387750471) (lf 9150612001129799385178) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 129758144512170) (lf 855785095008075808) (lf 129758144512170) (lf 129758144512170)) (lf 94567328710700)) (node (node (lf 11611185285) (lf 9150539923744552026166) (lf 11611185285) (lf 11611185285)) (node (lf 14027448519) (lf 6051207670890045292552) (lf 14027448519) (lf 14027448519)) (node (lf 2023639) (lf 936857586492899398) (lf 2023639) (lf 2023639)) (lf 963882479772155980)) (node (node (lf 62126769446953) (lf 1053947873035092032) (lf 62126769446953) (lf 62126769446953)) (node (lf 1843415) (lf 720652908340871180) (lf 1843415) (lf 1843415)) (lf 3473723) (lf 837755297430192156))) (node (node (node (lf 1695903) (lf 1053958868151468072) (lf 1695903) (lf 1695903)) (node (lf 175926223028256) (lf 8265105227498765598796) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 999907975236206612) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 87971467575436) (lf 9150566939844758159404) (lf 87971467575436) (lf 87971467575436)) (node (lf 1663051) (lf 9150639028225121796196) (lf 1663051) (lf 1663051)) (node (lf 201218144985190) (lf 828759099465662500) (lf 201218144985190) (lf 201218144985190)) (lf 963870385144250422)) (node (node (lf 26940786663433) (lf 8855464076158700388406) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353741) (lf 7305631303900850290696) (lf 132506252353741) (lf 132506252353741)) (node (lf 2015454) (lf 127556637278278) (lf 2015454) (lf 2015454)) (lf 981902375571374166)) (node (node (lf 12550856883) (lf 8855401031261475225664) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 6272586616372495335436) (lf 122610245066955) (lf 122610245066955)) (lf 3293511) (lf 1080949679992668188)))) (node (node (node (node (lf 1597579) (lf 8855473069064303984668) (lf 1597579) (lf 1597579)) (node (lf 105015642841239) (lf 1035940071326974024) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 828759097855049740) (lf 53332690034775) (lf 53332690034775)) (lf 3391835)) (node (node (lf 945853788618670227) (lf 1080992560946429992) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 14161633475) (lf 8634058127770183745620) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7010483408616565243930) (lf 61029808136231) (lf 61029808136231)) (lf 918820095219302428)) (node (node (lf 12953329821) (lf 8412580088802280210486) (lf 12953329821) (lf 12953329821)) (node (lf 44535388872717) (lf 127555160940592) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 101166210727974) (lf 974931) (lf 974931)) (lf 1053944576715079738)) (node (node (lf 24741897609229) (lf 1116994970222919738) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 7305703361494888349704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162391) (lf 1035953267949748324))) (node (node (node (lf 1122439) (lf 1116992771199516712) (lf 1122439) (lf 1122439)) (node (lf 34638576115755) (lf 1053959967663112264) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457250336) (lf 101165404733460) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506533)) (node (node (lf 1319049) (lf 8855301941074556616748) (lf 1319049) (lf 1319049)) (node (lf 125907840311429) (lf 8634085150467459645526) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664621465828) (lf 6493992592248802672672) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 123154362794024)) (node (node (lf 12013854883) (lf 8043699250522946633782) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1044912088490803208) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 936849889374634032) (lf 2023543) (lf 2023543)) (lf 123154362794056)) (node (node (lf 1062946280693858444) (lf 8855473085556978401338) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134471) (lf 882780301137838088) (lf 14430134471) (lf 14430134471)) (lf 3375405) (lf 1035913683047612444))) (node (node (node (lf 774704907278172292) (lf 125351037042728) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 174826644299830) (lf 1080989262411497544) (lf 174826644299830) (lf 174826644299830)) (node (lf 6913024067) (lf 127554489204756) (lf 6913024067) (lf 6913024067)) (lf 3441009)) (node (node (lf 8043618172539944263818) (lf 9150503889449974857772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 127008023044291) (lf 9150666044325327929434) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177963) (lf 127555698163744) (lf 16175177963) (lf 16175177963)) (lf 963864887586111532)) (node (node (lf 1026915284114751620) (lf 8486466144289054965814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 127556906319946) (lf 2039929) (lf 2039929)) (lf 1053954472319729740)) (node (node (lf 132504104607919) (lf 7896125303430559924288) (lf 132504104607919) (lf 132504104607919)) (node (lf 2040021) (lf 792710503452540940) (lf 2040021) (lf 2040021)) (lf 3350935) (lf 864776895194464284))) (node (node (node (lf 270349) (lf 1026938369496236072) (lf 270349) (lf 270349)) (node (lf 106115691389105) (lf 8412724216084984234060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603345245796859940) (lf 127558247759892) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506553)) (node (node (lf 120957017759884) (lf 8634103141776224976940) (lf 120957017759884) (lf 120957017759884)) (node (lf 1486246156249423938) (lf 9150666053121420951658) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 202317723713616) (lf 891813892295540772) (lf 202317723713616) (lf 202317723713616)) (lf 1008906381418037302)) (node (node (lf 1400875) (lf 9150620988537844842550) (lf 1400875) (lf 1400875)) (node (lf 131956429430988) (lf 1044923083607244808) (lf 131956429430988) (lf 131956429430988)) (lf 16510599358) (lf 1080981567373705302)) (node (node (lf 12349489316) (lf 9150566950839874437184) (lf 12349489316) (lf 12349489316)) (node (lf 999920078253867162) (lf 7305604284502109274124) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195211) (lf 9150503880653881835548)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150666010240467468316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076626847213796245654) (lf 963886874261880904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 882806691430170636) (lf 15101321423) (lf 15101321423)) (lf 3539291)) (node (node (lf 10182981046450943836164) (lf 7822239236948668891180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505150531) (lf 8855446078252865290324) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288199) (lf 6494019610548032061466) (lf 135805324288199) (lf 135805324288199)) (lf 963856091493089308)) (node (node (lf 1008911880453079196) (lf 918834384642572342) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1495239061920055308) (lf 630578715964833800) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 1044942876830105638) (lf 679987) (lf 679987)) (lf 918839886160166976)) (node (node (lf 1351104630041640972) (lf 8855355991966666555450) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531287650685304852) (lf 855785093397463048) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3293463) (lf 1080990363466727526))) (node (node (node (lf 4899282953) (lf 1116994970222805032) (lf 4899282953) (lf 4899282953)) (node (lf 1414164371814629402) (lf 1026940568519524424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321425) (lf 747685501624123412) (lf 15101321425) (lf 15101321425)) (lf 3424615)) (node (node (lf 1269787) (lf 963864884029227052) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 9150621006130030886998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355549880548) (lf 828753601639006240) (lf 136355549880548) (lf 136355549880548)) (lf 128652189450280)) (node (node (lf 1351717) (lf 9150503894947532996662) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 792708304429285384) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798679) (lf 1044949474571059248) (lf 7986798679) (lf 7986798679)) (lf 126452897726536)) (node (node (lf 11745452199) (lf 9150666026733141884986) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 1044946173351772168) (lf 14430036119) (lf 14430036119)) (lf 3522861) (lf 774704902646890524))) (node (node (node (lf 7527046286980775231620) (lf 136347495497768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953575583) (lf 1117019159478976584) (lf 12953575583) (lf 12953575583)) (node (lf 15369789635) (lf 127555160375316) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 18143888236565) (lf 8855392013067104190508) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035945575395639430) (lf 9150612004428334268512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 1044942876427452448) (lf 16175177957) (lf 16175177957)) (lf 1116987274916986924)) (node (node (lf 1324087979945549858) (lf 8412697182392592056374) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 62128917192781) (lf 5903651732698609958920) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924212) (lf 1044943978355015748) (lf 25233924212) (lf 25233924212)) (lf 1008922873824018516)) (node (node (lf 131954281685166) (lf 7896161332227578953792) (lf 131954281685166) (lf 131954281685166)) (node (lf 52232909840411) (lf 891789696731086860) (lf 52232909840411) (lf 52232909840411)) (lf 3473729) (lf 918820090991411228))) (node (node (node (lf 401417) (lf 1026940568519524392) (lf 401417) (lf 401417)) (node (lf 106115624272032) (lf 9150611993433217990732) (lf 106115624272032) (lf 106115624272032)) (node (lf 125909316706469) (lf 1044923084546768918) (lf 125909316706469) (lf 125909316706469)) (lf 3375485)) (node (node (lf 14966595743) (lf 9150620983040286703660) (lf 14966595743) (lf 14966595743)) (node (lf 129206375243971) (lf 765696606900404250) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507057856721) (lf 828755801064947750) (lf 132507057856721) (lf 132507057856721)) (lf 1053942377691824182)) (node (node (lf 129204361732267) (lf 864793387868880954) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 1044925282630533128) (lf 6107619411) (lf 6107619411)) (lf 3260675) (lf 1053962168632688730)) (node (node (lf 1507492) (lf 8486529200181396406336) (lf 1507492) (lf 1507492)) (node (lf 15101305051) (lf 828750301761896460) (lf 15101305051) (lf 15101305051)) (lf 3457357) (lf 8486466129995403804700))))))
set_option maxRecDepth 524288 in
private def p28737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136c2694e879bf209b2742c4db1b413a0e22e84889d03135c2684e7f867215aa73ec5b50b36391273dc5030ad539e608582669cef10342b545a589c215aa062c2390189164e06285930b4939d60ed81df09c606d2739c52b03f139c60de810b1c7139be2708da09cdb0a0c1654e6b851e0b02734c45d09a5399e14483b906ae0b6a732cde70c4a10ca000c0a5093e0002110ce610441398e1a783709cc313fc2b541af835e15aa72fc0290139397611f8e5b9c2619fa72cc01d057d395e27283409cab370c0ab4e538ba61482728c1e9049d393e11d8d989c9b0cec02d468d8a9e15ba345c5e30acd1a2626d856a8d0f13946d04683890a0b02340c6130cc919f66f383e08b27164c04e467b8b121482339c4850cd70a2416046638ace178c137428f851e0a34297465b806206bc19f805a8ca7153c20e856e88931a14315843287031804342422186ea11241b942198432149c11042a987020aa223ac53308e9192e1af8318874314d41d0439f8a6a0e7a1cec535073911de299847688e314cc23844738a6611ca31fc6730cc518ce339863e8c2319cc30845c58ce61712316c6730c6517f634186808bcb1a0c2fe45b98d0616e22bec66b0af9164e33585928af319ec2bc45e38bca178a2e9c5e50ba516fe2f285be8b6717942d945a98bca16a2315c62d0c551876316861c8c2718b4309460b8c5a182a300c62d0c01191632d864a8c83196c32045ff8cb617fa2fac65b0be918d632d86348aff1a342bf463b8d1a1912311c68d0c75175e2eb86228c43188432945ab8c4216aa2bdc67d0af5159e34585668d0b1a242b346818d02159a33fc67f0acd19a634385668ccf1a142b345218cd21482332c6670a41197e33285208aff197c29040018afe00022bec57d000115ee2bd80008af315e40004e1b8076386a6efc0491bbd37860248de09b5300f46d4430980960c2202fc04500bd016e022805a82c300ec0b0430b80960c2a187c04b061d05a601d816882cb00ec0b241638076058a0b3c03b02cd063e024818e830f01240c34189809206220c5c0490315365e0248d96831b01240c642dd807a0b72056c03901590166022805880af011402b405d808a01726c3c0471b0d035602380d481a7011c06940d9808e036216fc03d05bd0b8601e82e085b700f416d4dc185223702725c5411b313926234801e8b7b196c2de444986761122723c02b00853916102808c9b7f110c6df4e4389ba06ca2eac6210ba9390629285728b4719ec2d14e3f8112028a71ec12d02ad38ee1ab84aa9c730d440394e378cba17942f182748bd717ac2fbc67d0bed38d602481b900e50c36025830c8623012c1884e3388de055a718c2af091d198634186610a4138be28281de9c5b01b4277825709e609a40ef4e2b8a0a07722f4c66b0bd117c62eb85f0811b02340514e29847205ea713c37f1c4b105c1f1465980761962711c1730b6219d2710c1c704e9172e34185ca9c2301140d48e109c3f19c42ee4e1d827e07f270dc1bb02c1156e2ad8e198ace19bc34186808b63196c2d845878b0e182a32cc1bb0cb1385e6eb84348c2f1a0c30b45d9839e09b22e4c5c90d1a1762338c6730ce1181634186049c2b09b42c5c58b0b91384e34685c89b3314842b38d990cbd38362908e0d0c5d384601880569c1f00b4021459b8cd6166a2cbc67b0b2d035e02380d68b2319f42c84e0d8d1a197a2d6c0491c1916062c085ac8c8f1a0c3234e0d8382062a705c12702bd382601d81c30cb304b40b045c789f216162c28658805f00bc02140db808e036a2c4c5890b8d381e09b81390a5d161e2c386768bb317641374e058a721562701c53f05920ec2700c1e703f137fe31585870bc209ba2c5c58b0bb137f621a853506f618a4303839e9bf704bc01881569bf317642e0c68d0b8137de0f48df5846607e26f9c22f03f137c60f481f89bdf100c2b546638cc61482303c6730c0d185630a868d0b4d37b62a285709bd7187431685d09bd3180c6f3c68d0c29160e2c185c5041537961f18de38a42186433986628c1b180c346860c83af075c039446d8032006c2364de18382061a6efc1bf03110e0e20684e505660d02154c37d07060aa400085e70cf615e26eec4db08060c041a04ddb8ab237662198dd78ce219cc3144dd58a6a0dec1ce4dd3800e006c15e4131826204bc1274dd1849a093c6e7c049025e07040c44daf852236ba328c04b06a60a44188459d8bda127e328859c893b127424f852e9b9b07a40fb4dcb80ca01ac00f4dc98a66371e23b8dc58ace18cc33986849b8704c4099852e9b8300f41a982da9b7f0d446dec0ff085936ee274856a9b73110c6dbc35106e936d60ef8db380da047a6d8c5450a9a12d26d7c04b06a60c22224c4490ad536b621e856a9b570d3c01e828905b9010e01b80429b530d3c16d4da78ace09b434086830bb536960aa814d003d368e2748da1882215aa6cfc2f31b3b0f846cdc5670c2a3666346867e9b2f04d40c34d958a62156c2398d938cde18c634186309b23066c6c7c5670b7a196c3434d8d89d2362e204856a9b130bcc1f3455d8a6214ec2ae4d87812a03522afc5310abd3616298853d0ab9360e1c4838b003d36060e684fc9aff079412a823c9afb105c6bdc37f07c135e60e6819a9aef05740b945598a6215626bac35d06c229ea6b9c2c905d5) (q (ReplayFast.packedGroup 6 0x328420486e9009e2fbc0bc86ff1cd21be41618fae99433de434780c319421b227dacf910de52fce2048bf299430114024804719422fc40bc804f0dfe1a243744fb3823a0a027c0c4d71f013ec615384709f5f0a9c5fa47898096012473484d30f12113c7d6c2a71f5719947d4c60b07393e9e26f856a9f4b0bcc6be4fa3854e0e727d0c5311f3f17f47cec66f0abd3e6e23184d49f3305e46964c439d8a3d9a620c04b008e037c0fc84350a5a30de20a83fc97f7310c61b80e117b12fce2708c408dc7011402484e70dc5082e5fd8bf30472082a7c3c045009207647c34f978ad206ca7cac045008e3e4e20780f49ef301140238f789f230ffc61a420b808a011c1058bf28df714f429c86fa9f1b05e457f4c41809601141b78346986b012c023841b07f12fee0248c3517f603840718c4097f730d4022804917aa037c5fd4f798816046c0794f1b85e60f8263cc04b008e10042c14c3186fa0e7a5f5c11701e51a46229817905e613222c1c38707f5082e7c68205186231e40728bea802701843488f1b04163de400980ad199e0f4435487070f0a0794061823f0ba6160c28785668b071a447bc8f1b0416018400980ad07a21aa438381e5199e160c3c24f8f882a0f8a7c6c045008e324461980e517d93de6129801300c23de40564f8b8cd2161427b4aff8092011c1218aff1cb53e2626e856a9f0f138c0d945cf8c8a173a2e3c5c70cd13e163348c938c6a11c261ac0450092011c5f78c9301ca30d27c1c645098d082e0308013015a082c1298f798a9e0eec2b946e382a206d2105cf1b0d2202841058f790d1d13ee334858509f5082e34886e3002601847c180ad199e028429885fd0ace170c2e9823f0186082c3794f83845e3dca667c04b008e333a7bcc53d03ca3de27c0c04b009213427bfc52b03f9082e29e820a988b114c23946e39e36018c0308267188a1a3c37185310bfa176c137810d17e53df6338855e988b14c434880a103ca14f41058c018bfa170a5f9c045008e30045f945838142160a60ec2530ae5300660e8c4501c6300264bc5cb0b852fce5f98c969ef701140238c9517e2039461b4f79841615647bbc5890cf1160e061823f0b06173272ec0c31cb93dd61ba83468e130114023840b023203ca348c7090d223c6e0228047016603ba384c6e10026018405680a1016a1c241e8871b0a7a02cc2ac866d0b823dcc78d820a9ee7078c0fc4ee99dd2199a653cf0b073930e6298855a97e730e40728bf2983b037c0708bda8e131c24370801300c202b40318267194e3072667c38d08460ff2653c0dd00c2004c056806304ce107408f4c1d808a329c60e82551ee5307660e80e1199d3dce6538045083a1c440888bff01c6310a653c047192a329c0888255083a1c427b8c1bf026a058a70dc12d1c02386a7b7c1bb1ebd3db6019805a9ed721b443082a3109d3da628a851b07613d9e0bc8f658cfe384c11e4f63827604f42974f618a5e04f41274f5f825a058a7aec4031e393d6e03c808316493d6607f80729eaf14141a783729eab06e40d18f53825e061a7a0c0fd1e813d462298d949b2711dc6c98558852b0e3c1e182950a5d3bbe1c68eee9e9f114c23a4e6b806a39aa3aacf3900e6011c12747299e9e1ca415287549e9f0a9c150873a9e9b14c47a5ce191b093d260e68da69e8f161433a4f4588a211544b64f4389aa136c1844f41837a099a79fc1bd03b53cf61be8d9e9e7718ac3424f39809207040394f37880a03d279ac09301b53cce01a801e9e63040404780ac9e5f0ee4796c35705c13c561a98f149e57040c12481c104cd3b9677284329e53094c0bb824a9e4f104402a80f69e4b0dcc2264f2388a211ca790c37b073d3c7e203856a9e3b0e341fb4f1b84a609fa120c5670ba6090278cc44f09993c5e26b856a9e2b0a4416e42c58c5a192215dc2bb00160b12789c6691e23161427e4f0f85160af2786c52b091d3c2e30586849e13181431884710a360e72783c15103f93c160f481fc9e0708bc0ff4f018806015406680f49dff0acc1d345e58bca189a77ec6690c8a1322146c5290916122401a828d05791556159848e843b1554055821c9df707a477cc183049d3bde22e84cc9deb100c18083f49de710147774ef18c4e10ca777c0cd07ed375e6eb85589ddb118400f4eeb8cee1562774c607073d3b9e33785589dcb189c31486050ce20e7c28b85589dc7118422f801e9dc30e1c1fa4edf8a2a156276ec52507e93b6e1ff856a9db310243444ed783aa01ca70fce1f04dd3b560e6819c9da7106c2b74ed1845e0a02767c183099d3b3612c85709d9717fc30d4ec983d2092a763c1d90a153b1612985709d8704bc0c44ec18ab219c43244ebf8ada093275ec11101cd3aee7138eb98c323ade33885589d6b114c2644eb386fa0f9a758c54f0aed3abe20183fa9d5b0a2416d46418932190432f4eab80660162754c463099930be20580f6985b30bc24b8c2c84ef06f413b8e2e9d4f00ac02c4ea58202023c0694ea389d20d22750c54f0ae13a7e04981e901a5028e10280a29d3b0eec0564e9b82ae07ac0fc4e6989b239a274cc0d301ae02541fa4e4988d6392274bc40f0ad53a562a8856e9d270a54149852e9d230ce407680589d1f03b42b54e4d835a3932746c63f0c320f82745c1e703ed39fe19d8e7e883b153c20e85729d13) (ReplayFast.packedGroup 6 0x3bc23c6c5450aca01ac01d8d1106ea0dc427f8dee8d0314fc3408e028f1312bc35d477d807600e412d82188eeb37e41374771999a05bc662476d85160c223b4c5510ae10fc61f880da8ecb381c0b04761871e0a64297475d9c3e157a3abc4630a32145c75484cf05de05dc1f08deb047917462e8861d07c51d4e322861a8e9f00ec0b1801500e51d2e337863108e118560f280c31bc9039e1f1861501cd1d1e2a6856e8e670a9438cc45308e11c56205844c8e27089c70047118aa2096c2b9470f871a0fd478a83c48e070a8c23846fb81fa3ce237cc51b073611d237bc6010c6d1bce2458489006a3c3a377c04f0dd719a42ff831e8c9707b40fe43818702192a370c4ed08aa131236dc143038e068235fc03300bd1af66a68bad05ca354a1e4c0f30dc60f2234dcb811a160b9468643c9845e03cc1e4869b0a8a0f2234dcf87097215921e4c0f31f0e0f2437184b68a9333fc68784c31a2d0f26031801502c203cc7c3822f07921c0c36183fd0f410f26079822f009601242a4869b07921af435f86cb89da357234dc6fb01e608bc02580490d3634b46ab85590cde18c4365879d09863572365c04b008a012473484dd09a61e5c0da844f0d5704fc239469b81e608bc031801502c20ff46ae804b009213b41e486fe8a93018c00a8161045e1e9438386c707fb057468a43c989ba134218bc0f30dc208bc0ff813f02a20c5c1eb8f4d0e350c5e389870f0e1a0c561528dc881e703cc18a871b0a623d2c370431581e61b2c370822f000a00541fe83d90a8a159418a8715062e0c5438a86cb00c6012c02487190d5607741e481c902ba34147348cfd0e2e130c68443c98e261c643658063000a005435581dd02ae07240a1815d19cd0c5e259871302ae1aac0a1815d19d10c5638886cb00ca018c0028015096212bc355870d0e3207741ba871302ae07240a1836119e10b0e08e827e81e703cc1ec80f31ef20b0c7d0822f0dbe1aa418a8409062e30d43c243178dbe3de435481e501863b647c687aa862b0114023875b009e3e441e4878481e73e84079822f0586079418a831718f21e1436f8045008e15247c986a88a931d6c0228047009e0f260618bf0862f103418b86890f550c5e36f8179081a31e43c28045008e2bfc06180f50d510c567d080f30dbe0b0c0f2822f0eda14d418a869b079215243d587af0f2601941ba8049062e0d843a346cf8a8211546cc45498096012426d84d3089e118c6cc85410f490f267d080f3062a0b0c11784e10eda1a6c36f81e5009601242a483c91cd21eac0bc86db0c061b3c7098455047a1e9412986e78a9a15c236dc39d053a39cc24446cf82f214d40f286031c2615fc11e869f8a6e3b121e4c6c70e8e1db436f8017000a00543cd82c102ae0a941e4469b8096011c1bc837d1d5e1e122a4c6df00c6012c024801509a21eac0bc816100921b1c2a484ad0f4a057467f45498d8e1d1c3b686df002e001402480150f360b0437343159f4203cc11783148793050c67a431782f234a218ac75b0eda1e4c0328017000a1be43a340f3845e01940228017000a0c5c36a869b01e61a7c2a48ccf0aca1b3c1b882bd07921d8439c877d0ea60df4150839d183e180c6f383e1062a35221e4c22f0d3e0c5c36a869b01e615242b286cf00ca0dc41e4872f0e960d6c2198627163617f236bc14308ed1a7e11783170daa1a6c07987750eba0f2629a8045008e1ba408680ee81e7019403080450092011c63c840f079203cc36b842d184a32ac6958239032a350c13c8d388d371b5418b822f0db631e41e4869b0d3d1b6e18b86db07a21a7a36dc6d5062e08bc36d83d10d37019403080470ee210b434d46db845e011400b8005199e151436b875d0aca1ccc1cf874f009e0a8415e8c1e873f100c1cf46d58a8a1b4e20a856e8d4311442998d98862f0c5c1d4806500c2151435086968d9f10441cf46a1808a011c2028bea862f151418b469b818632aa18bc317075201940308697885a15ba1fec063002a058218bc22f0096011c18b868f07f50f4e1af8448873f01940258045002e00141cf82c106860d2427f8374873f0194025804509ca12cc7ba431798f20b0c2a181e5008a005c00280490ad2100c15e83170e721b6c35087610ea60a84027853506f61e2460981790f190c5e2018c7905860c5c36a86d30a6a0dec342860b073a0a843674317845e150c0f2839f0d1e0c5a1cfc4030ad231e402580490e9614d41bd86851b32182c2278f2109a60e7a18bc04700960ff420a8c79008a012418b869b009e0f4c2998afb0eca05e4734876887a71a14315843306b61cba18bc22f0a6a0dec342860b073a1a1431586690b7a012c02381f903fe14b409f83fd082a1ba4219810d062e0a040e281a0873f14d420186850c561a5c3ab817918822bfa161cfa1045e012c023870705861bdc1e986f318f21bac66786ef073e10541fe868f8a5a07e21cfc5350d0a182c022804706f61ba4086839f01de1a3c06f8f7a8dcf055c152814319d90f4e022804707a61a3c7c986e68dd33cec21a46e787a61a3c37586f700ca005c00286e70d92104437486f986e20af41ad82a11a911b26022804701e90f4e06183d10dee0f740328061008e10b43778e27082e1874581868485873e84383822f1f6a0f4c7bc868f01861b240258045002e001402480470dd6))) (q (q (ReplayFast.packedGroup 6 0x1dbc6314d05806e2d023b7c5690022000c1d282bd08061c8c19483330d66105401e803905ce32246aa8ca91ab20eb41ef868303ee1dbc66ec52d0a4e0f12669c03d006e2ef263bc06b066a2c8c1b94c738f5a07343924c7182ee35fa3b1c40905791d260018c4d00b51ca6394874905461d8a3cdc5510f3531be03584ff064a0dca62dc01100060b0427282bc98ab33541738cd298a7336c1738cdc989f0dcc27284be989b138c2b54b49807a00ec68446b3969200f401b8b450d66020463646b3807a2d24637843f0d662d246388037007a2d1401d8c5300d60dd42828c5518b52d260358b4905ce0b946268c7518d631dc21f87ae989b2d2417286b3189a33c46274c5582de1ada627c2e505ce31a40088003001e31546278683090a055c1d28dbb057d315601d8c5502da1ada626cb4905ce313421f8441189701f46254c4d98e6112c03e8c4c98830f5415e4b49806e2d2c01b8b49079e2d040958b470172021459e412b806e34146204129825604a42bf4c4181722cf25a4c0371692345c21d843f07aa2d1c5a18c67188215aa68bc039006e2ce401d8b490d6601ac033803d04061dcc216879107b60b241d7838708021e2c1d3854d18ce1564684c66f0c621e1e2558479853a113c23c84710f0d1ace01b842f06c61acc5a080b9167a00dc5a3842f1696341601b806b06ea14140418b3e99ff116c2454aff95fe2e2a67eccf70ad533e625f84bd08b6123a67bc0690a0212fc27381dc8d670d8c03586b319ee0b9463a8c6b0f5f0dc458187ae99ef1acc638c03d18e11ace1b1820300d600f43598c6d06ea00ec01e8c5318da141462d816f19e91ace1b180110006003c1728cf118d21acc1d28cf9057e33dc6278dbb02ad33de01d8c55040633da67cc03b18aa080c2428c4f19ef05b467ac6c51bb2157a359c2e519e231a401d8c5504061a0c627816d0d6533c6035837106ea14146768c5980fe3162677c3231cc133b61998e6099cf352c1728d50999b353c662c2e51a911a0e00880030d051ace3628ee50d65326e1d483da990712140d481568f331e642b54bf7867e15aa3d3c7a71936038c60247a781ca037c5fb47598ad6139426f87588f3313843d387ad0f32114c3a5855e97d70cf42b54b61870a103477f46b9895a154c35c4b5f86021332254c54d09512cee2b58b238022000c27084df057d1e5e20783a68f270e1c20083a685eb0a1c17a472380ce00346d080d48d8310042b546b58c1a2cf458f80e1167518363068b2501c62d7a306c0e501be2c8a101c6b50c1a2d8c2b182030e460f5c360472d874a15aa360c069007a00ec01b801100061cb45d18d0d19420b0425986c103be1e5a396c069007600dc008800305ce0b8c5c08ba1058212cc360848503be1e4a391c563007a00dc008800307ae0f443b98723096212cc39647238d6e1c8c034803d006e1e3c0ef81cf17260b9c69a472d8f160b04164870199422e8a101cbeb0dca2d8c2b186b5007600dc356820309621cfc0ae80811701080e3068b6317d61b9435683d10e62150c1eb872d06f614d439b85630e3a2d842b086b500d200f401d803903be1d0c0e78d0319061c0410186650972113c2554cab806e2eaa633c03716952e2601c803716b92d8e1198c1e8f4f138426d87a696c300e401b862b086a1e7e08680bc8c1b08c41eb860d183d1dae22884708d270764140460d8d261ad4008800316c22d0c16084af09660f443cf83610c1a1daa3cfc03d0ee61e2c1648c628c1b1e7c3bb837b1c0618347904b618d2600e401b87370e5a0f4405e8731021a37f2349c69301021ad2349c6b500d6019c01c80370022000c633872d07a202f408b869317d637d40ff852d1d3e2d8438082c117522e845b1842d0e52038c7578403165e0cc42b54b6180d6019c01d803700062e245b0842d01c62ca402c8057080606ba633c6b5007600dc008800318ce2e045d082c10efa1c02633c6b5007a00dc1718ba2968700f45a182e705d2319a5a1c03d006e2d141718b4299430b9c1748d468e031c0436086b6988300440018481058130d61188c1f8a8a1592609c4e70ad51b0625986ad06c21b025f5c54b04521aea3c4c1cf04e91c0625784b30f122fac1b0870102ba1e7a3c4c4af0f112fae37a815d0f152c6e03583711bde2c0e035837509c20dc257fc16b17392bee01b8b768f5f0ccc2b547a584a637b23b8c77116ed1e860d181da8f3b10142b5479b807600e413081ef04451e5627f8e768f272df40b58b928f1b05bc0b68cee8f131b940ae873e8ecf139c0a88f0d03ed1aee01d803903ce087a35ac54507ae0f4411986b50add1ae601e803b08b6129a35ac06b00ce10b42a2803d0022000c2b2878d0d720dd46a786bb0ece0b043c486b505921ab23b3c037174e00f46a78d4905ca1ab235dc037174e01a40b7816d1a6e33e40ee81a90d791ae60358067085a1e342a28565006e000c00784b109661ae435d815709c615ac202840306e201645d386bd80ea308a35dc01100060b0401b86bd0d761cfc3b38795054a2e840b68cf48d77004400182c10d761e4a35ec03d006e2e8c0b68cf68d77125c01e80370d791ae60088003058200f435a86ad0d661aec35c82c9054a351a3cbc03d006e2e8c0b78d348f2700ec01c87310e5a1cdc39f873b0a7e14d41bd815d08a21b9410f81e30cc2) (ReplayFast.packedGroup 6 0x9c05c81ad00fa0b941738089007a314c04f81470d8a32ea0a3c03b198600840b6812317ee051a0d6c22b004e0b9c17280b9007a01f462985f5013f01d4603408784ea10e431585e0804f08ac09580370006003c0d68221174e0b8c6558ba1010e2e4c04f8023004e2cbc6418b7c813f1bd401b81ad025600e45aa808904422e9c11582e31742081c1d68087172611e42cc859106ca32ac01d8b81013e316c3418b7d024615ec14387771749027e01b803916aa022401d8b8100ce0e6404f80dd07aa047c13c83cb04322e7c10286ec8deb00dc0d68221174e08ac1718ba1195600440018758840f0d940d68037045608845d382e3174232ac01d8b81007a00e45d4844106c6081c37a82190ada2eb410f84970a5612ac3c5420784061e4401b8ba900722d5401d8b81007a08141038b9f0ab219bc2b68631175a125c3c3878a88f30d940d68037045608845d382e3174232ac095803916aa022401d8b81007a028c5cf86b1175211041b182030f2215b45d684970f1612ac2958479043e18d437a8675040e1562110c06b06ca112c1b88037035a2eac1b282210f1e2cba110c33900d608823c7c037035a2eac035807716d6112c1ba850500f22e4a382cc7700d60cdc1b885ab85da15aa0d6c22b00d600f4173807500fa06b46738d59184e335c19b859588960dc20d6c07d00fe01d411582e7035a34dc60b8795198d06b603e807504560b9403581ad0a0a0dcc1ba8595066e1e3a2cac44b17fd06b603a822b05ce00f46668c230bea06b4280856a835b00f411582e7199a01d4611807d035a31520a3c01100060afc02d870508de06442ca85ab028d17d60088003067a17d20d6c0690006077c0ee8117035a2fac02c4b3b8f320dd2599cc4106e11dde194856a8d630eb4052422b807a1ddc6a8803d0eee08ac3588b330102353a599c03d0f2a01d461047058022000c02c82bd01ba1c123cac06b00063a44110477781721ac23b1c1cd04e91d266af82e91ad51ac6115803d00761d24660876319961e5459981ad0eee06a465c816d0d6109de13b83708d63000c02c803d00d615ac358840b06e21adc1ad8ce08eef2ccc0d6803d0ad60ce419e8776966700f4034800300ae016c2088ce30ad614040ee4795807a01d4602477799b60ba4670476380fe08aa3a4c07d04551c161cc809e8d8b196c2b546b38c0a0e72309c56319f917d61d282bc8b370ec43098eea86cb00e401b80bc82b7166c0448e3f02b615f213bc4450e9108ae01e8037174602e45b7822b010a2eec22280770e922cca115c037007a00e45ac812b174608ac05c8b6f011202942cc8277006e00f45b7806b06e217d41b2802300522ccc19b8bb086cb00dc01e803916b2022401d8b8500ee2ccc19b8bb1064e1acc5dc8b8f050a0d92359c00300ae00f401b81a50eed17d62c88037007a00e45ac8b6f0112037403b8b33066e397c5d84365824e15ea176c0110006101c3b1422b806e00f45d180b9006e00f45b78037007a08ac13bc085177508ae6698037007a0d942258b6f0d6600dc01e8359174601a42b182ed0bea19d42af87ad04ee08ac3628e2f0e4a073c5cb4277806e00f42b1803916b200ec5c28705040a2ebc13b877781062e5a359c77706cb0ea401b803d174601ac1b2837106ea334c2b1879507b5175e29483a686cb00dc01e8bbb174602e40428b6e8257175c3598365167604ac6334b3b8bae34121b2c3650bae2cea625c03d006e2d5e5b68b7305c62dba5a3c03d006e2ef45da82e317852d161718b8696872cd41718b30967f2e541718b9a8d67175c1b286b316862d1401b8b3b08962ddc2b18b3f0ad613fe20a84fe968b2d0c2eb8365007a00dc5d18ba116d60b8c2258ba68e9315ac035833b0e920dca5a1c6b3082a04341b285d7167e15ac01b8b4b07b213fa5a0c10d006e3d6c03b8b2c8e5301ac1b984df0e512cfe2228b3a967b00e401b8b5705c62d6a59dc03716862d1a27fc56909fe113259cc039006e2d5c1718b5b16ba11142b184ff0ad51e66222856a8baf175c03e8799007a350a3ccc5d7007a318a27fc06b09fe313a3b7c6750abd175e17382e506ca01ac01e85d7199a339c3b783750a0a01fc699476f889601f466845d786ca0b94173876f18d6175c2b1840919fa31622ebcc6919e231aa20cc4190bae16823c7c44b19a11dbe1b282e505ce1dbc0358c6906e6141462c4777888a39823b7c2e518d60d96035801100062d141b282bd0ede319c1738c7507aa0dc23b7c00300220d943acc2bf09021cb415e436586ca1d64204876f1a1231d23b7c3650eb200dc3b78b47066e112c58f807716791dbe3b7856306ca1d642048cfd00ea1ddc19b807f18b91dde03f8bd68eb30d943b787590eee0a7467880b918951dde5a08c748eb300dc5a38337163e2d2c0358375006e141403c8b3e86cb2d141738777006e0c4c1b2807b163e0cf43ac4777968a0b9c3b780371696158c359803916720eb4008800305821e6469c83a516761e3c1e387768f33004400182c1074a1dbc5a2803705ce2d2c2b1829d06c21e625a2c03d0f5e2d146364d43817231225a2c03d006e02045a24d3989e612fa695c1791afd345e01e80390a52148c1e247af8f5e111468447af80d61eba5a0c3331a111dbe5a0876f1a1331dc2b54b41807a00dc5a08c6305ce31923b7c03d1a0a)) (q (ReplayFast.packedGroup 6 0x5dc75a4beb86f615fa5e2c451178314e46ca4bbb8922122c15b8eec9773178c7104bb78a6a329a5d9c4b10ac92ec61b78506975f15142b74bad8a822ea6299855a974b00c402f431d854e14d434286670eb21804316831d032e17825d1c5650962294a5b9c07103b62dca5cfcd8f033d2e6e02786850c020c725ccc2bd091d2e5e0188058972b04443314b8f838a06c25c5c16b04d92e262d485e30222093c12580bf04a63af4138804d038a06ca5bbc2530ae92dd6129826c96e70d342854b71872a03441fb4b6f854e009a1d0cf0b07410d4e148835306152db61bf8d9896bb114c5adcdc508e52d6614b80951b960c425aac54f0a5d2d4e2a384aa96a30c441a6834a969f375c21a4b4d881a0ad41d34b4984aa1e525a3c0030e891c76001871c968b37ac1214b438a76156a5a0c11300e52cf61308b3c967f3b5c2854b3d8aa215da59dc54d08b612aa382c60b0c6d144638285110a2613243a983e68e0b19fc77e8de70e092ce62a684aa820314e476086e0811f040404780d4966b1d841884b3388a23e12598c4551df92cbe088881c96530e442974b2586fa3acc6f4839c9647178c1364b2195c2259c1fe88888c4b379c312468b8d1609c258dc4551ca52c0e31f864909912bee097848e95030a946ea47af85b612aa3ccc1110f2b387c6c24153856e054c2474791822206b23c7c5330eb11e2e29d8eb68f0f01b406947778a8a15ca3b9c11114151d662298efc8213042474e439f98f20e7a2cec3590b391bb620086ec8e971014777474989b23bda0afc10502bd1ca60df8d968e470c34185838705160e9a382c51b07cd1bd61af84328ddb033427946c5895e159425284a30386083c1ab83b91d5a123409681608d73363c0ce46b79d7235f2359c25b0ed11a9e32a84f88d4b050c79146a38376059a34ec12d02c91a6622e84d909151a0e7a184ce8c9f13f47a3855e8c2707a4126460d88463c722facd571aba130c69645e1854e3d3a2d5cf2308e6114c540459d85ce1d222bdc24f03463742281c2a7054a21321f8cc2b00ea2ed20afc09507e1048e091815e89ff04bc0ab44f3870e0fda277c52f051e1206233801e88f30a246d443af826a377a1cdce9504cd09de11985648457136c23482ff099908860ed84e303bd04a62058c4c813f045c13f40278a7211443a58558800700e401b809f004e08ac0948277000602e45a64003807201ac008800305ce0e6c1b882210eb2323a1cdc2e505ce0ebc01c839b007202e41998c7a875f00e403583af06ea02e47308c7e875f0b9c01c839b817231f213bc07d013e00e401b827700ee2c82176c41101ed09de01b809f007204a4013822b04ee08845ad85f517120d8c2b18cfd16a62fdc5c48037007200ec5a8801100060afc2428b4f02d61ada13bc037007201ac1ba8371067239845ae4129813e08ac094827705ca111422580390ad631dc03e8c7a84ef04a404f802704561e6463b8b388253027c013822b044209dc5c48563025208ac04f85ab04410b460f381fc84ef08ac04f82210072009c1738c8f0ac600e41768cfd00fe3212110c039167a0b941738c8a840f10341d3415b89ca362a0a3c37d073904ae1be86b282532c8c24084be813f009c04f8129025601ec094814707aa316c2d54147804e027c094812b0172051c1e5808518b600dc59285f50ad5051e013809f025204ac0a383630252009c05c809f04562bec2b187730f220b241d785590f1615345a44147804e027c0948085025702e401b812b028e01dc5b94147825602e40a3833308f2056a0d6cf3b0871056e026803700ee0b42095c0b9006e04ac3828b2504ee051c1998478825702e401b8b73166a17d40418b9b0c262f0a094c09f004e02e40ad81ad0252081c095806b04420dc213bc083165904ae05c820707aa04ac11087290f3108861938b40825700dc0954207806e2ddc637806b0f320dc467783748257020c5ca4129813e056c01380b9006e04a45b88083173104a61158287004e027c0d6815b017204ac0358037040e09dc1b88b0306ea0d2411084110806103401487230c1a1a641cd82a50d4613bc09483d104060eb434e41298d3214d404f812b011200ec01b83db0d4e0ea435c855f014a1a9433685990a7215ec03b8129165113be01b82d19eb62da213bc0b9088a10fc1ec856b006e2d045bb84ff16e9088601b8b6d00ee2cc2103ce7f00d609da0d6c22b013e00dc0ad8b3f004e02e40418c4a82b7027c01380b9045604ac01b81ad18962d1c2b18cf702b6081c67c81a900ee2d0a0adc22b006e027c0958027035a02e4625815b010a2eca0adc22b006e027c0958027035a2d1c2778221092e13cc2b18089050633f40ad83ad0d621674168415b84560b8c04f8037178210ec0ad8cf50d6d056e095815b045513be5e282e3176d056e24b82830052056c32784ee844300ec01b8b45170506b605c806b007a00ec01b81ad0442140c2548bc908f2111458d83710e46104419c860d0d4a125c5c544799cf60886035837306ea081c2228dba840f01a40ee41ad80d6081a04fc027017208ac035800305ca027c03e81ad0e0a337c03f8cc91c9a141459d4219888a0dd20d6c07d013e08ac1728027017201ac0d687af19be081e2b1850519ee2cea0d6c07d004e02e403a807f17f9051e035801100062cca04fc22b0256) (ReplayFast.packedGroup 6 0x19bc150812a8da314d40f481fd027e3324300889887cb2d441c186d11bee3cec1f28383119e0bcc0f4857d017e22f41ad8d4d1aae105434688d887cb37dc1c181e903fa04fc1f28a6d13aa21842988601838e3de21f2cdf7070607a42be80bf06363e844f4431b85e614440bb8ec904a60c6c298851310e636240e38c54863717f433f86851b4e176c6f38601032a09bc1f2843106351bc62a28d168da314d43688df70de224dc53a46f196a20e0c146c1e903fa0a34256847b0a6a17f433785f30abe291c56882a106b635cc5db8ab506f22d52146c535051a1e0c3cd8f4b0de10a3629a85fd0cde07a42be81fd01923bc400a84df1bd63694244828d053a0a3c5aa8bb70a6e0dec2ac8ab48da307a45a883830afa07f409f80c9017e3bc400a8fc10e9a1c7c2d788d70da237ac6d2855f0cde185c7138f8d11a11c7e0f48b51070615f40fe80c9017e3bc400a89dd0e3e37ac6d2855f0cde185c7138f8d13ad16be29a85fd0cfe16bc3378de71ce610543a38b3d0abe21a4542893f038e35da3a6c1e90afa02fc778801509be12cc3a64d17896607a42be80c9002a3bba3a6c5350cfe309c6f3829d1ce6389c24484151bd6345c3a64fc183d22d441c1857d017e3ef27dfc2f309be12cc592829d091237ac36a82029f7b14d46cd8e1e8afb137c2be46c588b61b127ddc5310bfa176c0e68e211f7302147894fb7817e3ed66e881fc9f27179c12c80c71d923a440c48f7b825e07f2748c0711f25332629881e91de200547a586671d221bf475b8deb0a7633247bd89589efb0d7c78949379e961c4c49b464f839e193a72fcf7d0c312d467d0838316a23ed42f382591e1e02fc5748ae7159629ec72f82f30c36191437086e715c53ed65a883831bee2dd657488f5154227f429a81cd0bfa19fc2ed8de71cbe02fc5ba861296a307a46f98b509f273a84788c42d0ae92d465a883831bee29d44778a9915ae3e4c4fb4b519e222d442f382591e1e02fc57b8a8906be355c7508ac296a307a41c18df7155e240c504853516a207f409f8f799b4e3ebc6c847a5839a1e92788c1e91be60e0c7888f791bee23827bccf111ef207a41c18df713d229b40e682f303fa374405f851102ee3b24129826d1b4e176c2898fa98c2e36223d2c7a51b4d3c467bc81e91f5237dc45c88d706be07f44158dd1039e3c427d4c5351ef207a46fb8fa913ba07342b381fd0b7e04fc6d38d791f5f094c0bb8ec89f5307a41af8f9303fa212c6e881c91e2302fc70f8f110c353e4e1af8535039a3c4a7c8c1cf11613de61c18f791bee2ac27bcc1e91de200546fb81fd0f5a3de40a68deb082e350c5628f8d871e2d527c2c0030e853d1e7a384fc9ef7154c2978391071e36940fe44fb839a13ea7a1c67f1b4e379c1298f431c3d399673283e097732ee42b34f7986fa14d46cf8a8a9eeb0d541864f5b869a0c327a1c0bf0c253cee54c85311e961c4c4a14f0f83d208c40fc45c7839a171a77fc2291c013bde6f383e29de305540fe4eef89be0a340fe852f08be3692776c35f06b62742775c35f06b628aa772c4151d8f094c3bb4ec185e61b541f24ead85e61b8274ec1cd09f133de05c80f095f704fc0d045e784b233da2dac355061515f6127824d03822bea0f7c2a11ba905ee6f18d88815702ac0f74125824a15f42da817a8af315e42f382aa9d23333405f86850c3a3a447394bfd88aa2cc42bf817717f93a5620a85729d23105459e45ff86fa0a841ad82f3073a0c642ff86089cff02fc0774e7386fa0f8a72fca7b1bb22b2c6c48ae69c9b016c07a4e3f85e62c9270fc37d1b112bee57d8189057b002400e82bc8ed309843b44e0394ce2a5454e82f30a2137f628b8bb69bd7118422f8d428e97108c3a549498a7a14e44a44de983923c4a6f2c1c90335377e0e3826c9bb32b2c1be8aa09baf391c05e4da9808a012c0328f749b2f0dec5db448785b612a200ac047002a32ea1c1c383081e07a40fe84870ad5355e71384171cc92d661aa8bae8707103c7d381e903f20e9c0fe838907160e1c0a681551ba2372c5ac80b906ea03dc1c1805a9aab115427684c69a9b10cc31283e49a8f0e145aa4d4383e2007c69cc0c91975342620b8ac49a0b23bc71388e699fb2b5420b8ac283e307c40f9801e99ef09342938ecc99eb01c40ee4cf19b12389c5384b5195ee0734481495396a20d221d7c1b90311088e29d853d12a507be0f782610aa20ebc1114cef80e210b2673c2590ae5338e33f8de71b11337e20b8e651af9336e1af835b14c1335e1798a8499a716ec2ee826d04ea094c086824b01ee05dc026819c999b07bc130824c999717f42ed8274999314e429e897289df15342774cc385160c3a660c1c71111119e233852e875f0ebc1254cbb849e09340e081889973138473b4cab86b610ca653c06f01a9323e0278ebc9917137c22d84ad091132162a9852e990710041c38035074d31fe0e38da695f72bec0c44c7d89c63b1a63dc13f1b2931d663a871898ef0dec399c2a50e6631d67d4863698df0df4636c37b1569319e1538b248bdf18842f74c63822e03da62ec1610955316e15382a514312dce5b9830c95f7118457d4c5984a609ba62acb230c3d313e1538bb6980b0d346024c4b8c5a1772620c0350581309e1be8bb698430a9c7844c0782863652602c36f06192ff60f1824e97ef)))) (q (q (q (ReplayFast.packedGroup 6 0x227c0958025114214c409588db1e961c4c4b648db8256236c38985310cd216f4342861d0cce3d2c0f4891312be07f409f8dd1017e387c49c8e6f12de35e47d78f4892271d2c3c5895491b704ac38981e9122e14f42d789f31d6e18647828dd1017e387c4ec8e6f1402245c29e8eb70cae211c0e4836709f922867a68713128d227e0128df702562a940f48df3025637dc47d8adf0a6a280c342861d0b5e2b3c1be8511157a153c48982531b4e071c449451183d23edc7134025844624cc012431d8a7a364a012c8db0a220094111874b0a9e0c74474837d122a22841308ccd017e227a48acd050a210c7646d8511044600942a7831d0ae1227e44f8f9c863b0984129874b0a66245418e8cc11b4d0c7612985331ec239bc63f887d063a218a49ac5331b4d24564fd891508a614f463d8f0491b7088c46d893384b23a82253c4bf094d236e01289e311b62a7428882230e9624cc3098ec9017e05dc7018e6f153e073443581431bd6066a499c2611a0a2512288c2230e9600942a78df71596376428885331227184c05f89130d0914460128df71542088c3a58df704b227f412988f50a6624d47a48e6f15d10096111851100491ade3a385091ce2141a288c54f1d9a144435b476f8c6a1dba35bc6b71d41244e2b988dd8c3a3e3a417c8d511ad1ade6fb874b0d6e23bc1be89030e6623323bfc4290add1ade6fb825303d214cc35b87599c3a2d7235cc5330bfa19fc5ae86550c7613e40c98e368d6f28246d381c7113113ee56b8e6f14e90096111874b03d23e4c01242a9818e05067648f7b051902ae3388cd2804b1adc11180ab03d21dfc4178ec902ee184c05f874b0a663414489894b12861a143ac861d05e624cc2088e6f1d62253420a81cd0d7213ec1f18f131ae600940a083610551227e30b8e9507c51dfe0f4877f105f237444f84530a7a31ec0fe477f84a614cc68289131b4e071c41746b7844637dc2a78ecd11c214cc76289e91b4e071c439422384460c6e0f48df2844716bc18d85331bee1adc3bf8e6f126a1c4c111855a926b2b9c56588f5063a29ea3bfc31b0efe1c4c1118ba88eff16bc18d85331bee23d45ba89fd15d217f433485db0b7a1d8c086888d05da013436d46b79bee0c6c5508a8d0a762a7422988db180e21aa18dc5af03d214cc6fb877f1cde0c6c38981fd027e374405f893512821adc2998a9492832b543788a74926b341471283e512b2235449a46b794e22354561431b8b5e1dfc73781e90a6637dc38981fd1ba202fc35b89411e962a644708aaf063629b235bc9e913be27844f289d50a760bcc35b477f8b5e07a46fb877f03fa04fc6e880bf151e3f0c7e28d9b06fa33c467e8e729d6702e407b477f8b5e07a46fb8411151e07f409f8dd1017e3f0c3bf4d058a663d2a3bfc77f1f8a366c6828e731d66389c67e84fb1589366e2998d9a9f8b14cc5ae8ad48eff27dc4f8877f14113f0e2998f9e9c4b2d0c4a84a9791de3d2456b4a8f8b5e07a46fb871303fa04fc6e880bf018e2a3c1298ec9025e06240388f10951f14cc7e18fc50a7a3b9c31886171b2a311428d8a971c4a2a3a4a0c943152a25027e2c94d12263d2444f4fc391c227a47a48ab09f83033430981e91b2e15b47794bb38a8e2eca7dfc2a7054a286a7dec7050bc13e0e30581469ef30a9c1528a129d973b2c18c467d8cfa18ba69cc0191a7133260e38cc919a53d866d38f49038e222a7a7c05305d93cee2a1863e9ddf02fc078431d85e60c722a5c54b04522eca75dc35f035939961bf82f3082e3992748c24b04a63d2262ac13f03ed13ee17781cd0a66159c2df81a1009a35e433486351e9e130c14e8c5509f538de22984c69bd735346224d979ec232ea6b9cdc50e3135362df86388d73073435c4d179c6e13f22bec1cd1b0215f41364cc98c5a311262ac35906852fde33484531f052d460e78900964b11542a084ed0933057424c4a959b36389a058c0b101e10be621282f907f129ce0ae8b0894df0d5421649db9d661d4c26249d7803a0e5a49bc2631bd9236605f8e268b07103c06685828bcb179418c48d585e60a9c0a38b250c1202fc3228bf7049d234614782be919f0a9c6cb486186fe1e6e2a18d988f070a9c613475f9976093c00c875e8eff114c2398e270ef7379c317475f803a0e5c7b147518a662d723a6c2a7028e1c7e38284768de314d46e285e08da30a9c63a4601819a3ed2095c12b0b5f03340f48fb482571a1c095457d8b0a177a288c5351f3d0f9629d8eba870701bc1b8412b96a20e0c0f4857d018e07f409f814d051a04ac1f28a9d11e627ec44485350c010f961c18b5103d215f406381fd029a0a3409580bf07ca1d7c46d8a9514ce278c43586f105e6071c55085110a6205dc6d382531d910f961c18b5103d215f406381fd029a0a3409580c91de2005429a83e50ef637ac6d286f115962d0c7c68ab287cb07a41c1857d03fa032405f83e50a6a07a477880151f7a29ec3a88deb1b4a2d0c7c68a6e87cb0e0c0f4857d017e3bc400a8fbf0ea21bc2146c2591d923a440c4412b83d20e0c0fe813f07ca04ac4f288dd10de37dc0e38aaf0a623de2095c3e516a20e0c0958a730efe1bc4146412b87ca37dc2d788d51206157c09588c88b5f0e0c5a883e51bee07a42be81fd027e02fc36885af13b51b461f28df70da228242af89cf0257) (ReplayFast.packedGroup 6 0x15144bd811d123215344b98537088e04342ac866f0cf218c42f18763114a15ac27384e912da3d1449e8703125935260e682709a87097c12e80729a73106c2264d05822210d267ec1b7036a074c0c74cf1899e1ca42554ce9808a012c1a44cd3808e012c1fd4cc984aa09b2636c1f1003e03241c88c6c9983117c1588488990b0d341b8495183e225424a0c2b9128125462078d8312a2007a63dc2f3166127ee23089fa98e70e3c14d4c6d8152025a603c15512992ff6242829a962b2c542854beb82f2066a5ccc2b107120e9a4fac12f13e92ca62a98b2893f7137c4fd4a8f80962a3a5bec10b04992dd603481da9143032c45044878f5a121a5aec07103b52c560dc84ce958f06e40c34ab380da076a54fc12f03192a5e1b8850a952b040c06d476f956a1dbc5614a8f8516007a546c30f08be0a2c24749fb801200745cc49f580e2061a052c08901490a5e14b830893d70dbc02d49e586ae0b724f1c2e902e927662028395019627644edc5b507f5276620288d507ee0c2c0658dca93ab04cc6368a9892a3032404b80b301e125364a181f8928f250c29749458c76131a474c28912851e364748b7d0f1a33a24a1c1eb03da007a4a0c2b1126924561c688d491d32454474493986a20dc249bc35b087124d632581fd03d6007a48ac17102d62e02489cbab1a7605bc68a48f781ee03d408980da91e705440db48f1935635fc4b148eb846607fa474cd030f1a2e4a471c40f1d6523762088ea291ab10141fa48d38ac63522451cb151e2522861ca83f6913f0e4c185482f86fa186a3d6c55309491b3600186cc8f5303341fd47a385120b7a3cdc36d0ea91e0622984c48e4b0964125400f8e4a003a3b7c2f314e11d7e710885e8e4b0f54012472184c21b9a007cfc3001d1b761be837b13d5003e0f4800e818f0a9c06346d988a61e6a326c41b1de5003e00783cf0049186e77b867e8c0335340d044fb881615aa1f1ce0d1e4504ae08c8714818f0a9450e4011854e004200acf23140d003e0078601002a15141f18133025615142a685370a66031c27d88d5150a19a431a86a510d113ee5368aab05e6338c33f80bf17f90f8e2a284fb1532233c55a412b91c220bc48140c7955e313c5444015802a37dc09986010a661a143af861d017e1b4c1f14015801e180400a8a99156a233c53a401587b20092008c2a51421003e0958df31cde003c2a2854d026600443d486dd0f5a1d643d140119f6a031c05f854d0a8a0094737801500222384481890511fe114c2768c7513b60a74177861b04c6092c0bb8e370aea237432640119f6a031c05f8025002a0044299867f1bce0f8c20a857482670df41bf8a92802315342a28e6f04a6098c2b680110552043438a40118a66198c3908a0a801f009473786011a720054299875f0022003c2b8825302661c9436e8c73126904ce01280151a7218043af80110ae2098c36c852f018e1dbc6a1813303f91dbe14782990c351c865048759140d1b66029811905d9003e73789370ede003c0c4824b04a6000c7c286cd1e921c72095c3130c0213ec7668601062613ec73785330256003c03486d90e421e040c48e9089f715142a68ad509f623bc568875989da1ae2095c025002a34e430085331cde04ac008876f0eb22b523b7c0c70c020054012893703fa370c0ab800b006a186c5ac83108023031c292839700220a3c14b861b0c3f098c2b8461b88160aa41a180eb0e2a107c03942a986d201ca095c24d0ebe094c2a28a9713ed02ae3a98d88804b009409580ab1bee2b7c2988f4b0e262592146c5390ab502ae0f482a903d202aa0a0c531168502ae389861b0282103c1468531004a04ac0fe813f1ba202fc1e580ab07ca27b447185fd0cd221dc2ed85bd038e38840d0810d009a03da055c3cb081e27cc47588a10ab202ac43f461b82820e1c7e0428d804a37dc09581e9028207f46e880cd159e031c05f813f11f60a344498a03038e0f2c55e8e270c36187c2de85e303363ca4136402583d200920ebc1d7050112062a9852f04471194240402591a6227c11183dd0ede23cc012840f03fa37440638889051a27ec055855e8edf234c22981fd027e1dba376c2ad074d088e44f88e911462b24376822291d30f2c01248a391a6227c0a086ed11d22acc29d88a310f923b601a82bf11b700740ab48d3913e37dc0a081fd1ba20334063813f081e23d4573828d111a33244fe48b59dde389a451c453180d1dbe3b784728ddb033412683870dda15b46cb489f828207f46e880c7019a0a3444f81fd1ba202fc45183e50e260f2c29985af1e962562451c89f03fa3744066813f081e1c4c45188ed13ea220c4b08d850157071c05548a387963d44450c53b0a7a2542146c28d04b204bc125489f9bee07f46e880cd017e14cc2f38ad50cfe379c71383cb1585179e0fe85af827e1d42288cbeb0c5d10c62dc85da84e70e3c2328c84828304ac012889f02822a6c0f482730553179c12c80cd055109ce0958887025623c456d8273158e27e42988fbb038e2b747a18e6f14ed09ce29880cd199a3d2c4b2414184e6179c06680c704b207a40a04273913e009409588a111b604ac38981e911ee228c6c2866f0c2e16bc475837d0a22238c2a781fd1ba202fc6c48e7311a6105473788f90aee22d44518d850cf2178c1298827039e193c218827291b7)) (q (ReplayFast.packedGroup 6 0x23604682111fe502367f48bcb163e3fe45e780fd17b603e45e6806d014e058c0b0849304022fa4046859f0baa188403f8e2c814f2f3c07e8bdb01f22f34053806f00da019c0308af9026e04d45ea825104722d043d880e90b52159a053cfe900da2c7c5f380a71ebe2f440b88bd704f638bc0408be2814f2c7c053812d979603ec07fc07d179d029e5f384a1163e04b40538be501fe0b3a096cb1f00da05840df812d17a205c45eb8e7504f72c7c5ec817117ae09ec167cff9179d029e5ef83ad0926080405385a10be200fc1674e2d9c5a2f5a167c3ad059d3fce0368ff302c13fe603e8b1e9fef36341ba4ff5820a15da083c10701590c8619083729e670a3c7994ff3825a04dc0fe4ff184f62f627f7c0b7163d08461088bd89fdb02345e64feb963e3fa605d8bd886430c845ee4cf989ce33e27dac0730ade0d442854bfb83ca3d9a5f8cbf117f50ef61de83b70a5d107e20f856e99f73dc47b781b4819f033c3094c5f99f634540b68baa98af093c081824a966f306c7da8b369697317c5a5816f18ad3cde04980d29cf71a944274e51846227025c6c2311385128e17382e317690cce199845b0a9a2e34251433388b6153419984a29833013c60c4e4383ca09547b34ce9808a011c79b4c1589ca33a238bc1790e2d2fbe26f8f1e8e2f012c0228049008e013c60a8bef05e6030c38b4ce9881a0acc6744c33808a012472143339916137c28385091cc60ccc73d4bf980c6018413386e6971b019400b865305b52dee0bc8b30965b012c0248f9a964f149c29584a2928b2fac0bc89450b6d1e9e7098d7e83330444665419781c62fe20cac7a71865064e0cc8195164e064c5964195832a065c5bd4b7980c601840798266965701240238e5083332cac5bc819917193f9e2a6846309452eee2728bba8baf13942444555881a0acc2eb855488cf15342334f4380360e4c7578f4307e91186024804b1cd1052e230814b0aa93f96211868c9a9b0a9c38c44758342353423a4fe39f0e03ca7f0c11d07b50c7e18f86f708ed190e2c486429fbf38342384fdd82163ce27edc3371d551eb625f87ac9fb3060c0c281568933150424c4fd78d4614227eac463099d2e3e12a8d7f04da05dc5c74fd3821610b27e8c2551b4d3f3e0e289589f9b37045a94fcb838638240b0813703ed3f260e187649f8f096413e4ee79e123b9a703c52f0956085670382149cb3002472c48d391a6358a7e2c4bf1ac508560e1821502c133fe273815119fd0d166f68345175d1d7625684df0eba141a69cc54f085615ca679c3551d512df60828b7c99d715342524b7f82ba34e257fcceb15fe2dfa675cceb02de05b46794ceb99d605c46834ddb8a76105c6ed4fc187fe102c06a4fbb8056016a7dbc03100b519f61be8453054e11c4179867c9e370dfc78d4c9588c624625f8cfb7192a2fc27dbc0e517e12fb607280df17d938562a0815d12c134ee1a782e0993335fc12a8e14987f33ec69d816b1a2930f66a18572980714d42fe4bf597ea038c06f8c0297eb2fd40728c98986730cc5ef4bff97fe2f4a619cc4901c230f25ffcc3301c230fa5f8cbff01be2fc264ac0e319293ed60b78c108427059c0b182131c0d3ebe7b181869f27040c1248e989f1f0d543b64f859ec637827bdc28705993d8661c853d0a76248a7a5c4e309c223340278a1c9e8f034c794c0071e513d160f2823e9e8704140694f2980360afa77bc45b095e122a0dfc135037e05822dac28b0b69181626c86049de7138c0d84eef86023aba767c3ff08360fda766c4010c193b1e20b84349d8b153c2b784231d7f0d541844ebd860e0fd275bc2251d15256622986350c8a256423945a783ca3af412a85a71c2608fa759c035151d245621189149d2b17f437485db082a3b1c1374bf78a662fda748c85910b613b442e4e5781f2034a712c4e109d207821e1c3c307823d8a165ce0702c9062e14382ca827b062c0c3813d0999380e21f89388c0b117426744f3880213ca2f9c6050be537ae1298e949bb3118c49e4d9b8a4e14940668ebf1de51cc600187309b2f030c7134d3983ca08221d8c37b076125e61728d6292e704fc791496d8a7230e24b0c1e504aa08224acce37027e05dc0d8473780061cda4a5c3e9099924f626e8ece8efb08943be491989ae133a46ec05511b91ea620287a885f3100c17c415389d2054a2aac4e50aa9228620288a08d8b14cc37443458a8e1b121a1c3450ad20d0a1d0c53507411bfe29985fc8dfb074c039458787fe34e2232c46505b511367a38558888f073c6d343698ca624b422683d912f6111c4ac853b087e0f544a586fd06d224f42ac858703dd1bf637f86fd114b350c2ba444d87b225ec22689188ebb1d1c37384ad1ce2142235bc6b70dcd11362238359088a0f541e7894b125a256429d85590cde19d4302858503de24f41b789791b0236ec4524447888e194c4ac875d089a106c1ea83d912c2252c4bd892d06fe14ec4b6475d8ca625641ff896106fe101c4a5892d0eba19bc1ec855d12f525b6773875d888e181430b875d089a105420d8961028e0f8414e82a1054a0bbc49e8e5712d91d76204839d054224f2223c44707b225ea223c447088215cc08e8253123204343ae4833827e11da223c11d1232111c2a689730a8a25ec6cb8979189a22940868e050cf2178c71088329b2f) (ReplayFast.packedGroup 6 0x38240df8d41018a34a235ec0eb0d793dfe7078ba70d7a383c5d381a900fe34da7b7c07d174d17560e381430ba93dae293852b094917ce02a84e912a513161bf80c309890bae6ea85f305d538367b184511c193d8e22887028d030dfc20b86808d3312f434c4bd597aa09ba7afc1111eb3030c2e44f4381863a5a743c2551d0e385278ec2550eeb1dd470a4f0d9d2e325e64b8e149de714cc6b94ee986fa3ba22e4c2550b923a5a773c533172939ce1af84fc97a7153c5e985728c4b39cc3128d049dc301341a44ecb84aa3a9275bc7bd039e207a752c0c306fa17462e88f448ce700d43394ea3812e088a74bc2551e891bae60186270a6a0a841ad83a1087203943754e8b82221ba2741cf2901a51dce5748773103d1c3e3878e7d87763a9478e41358a4e14b409a40918122041a069c0d307f5024e04980d88b3714ec1bf84170b3539961ad8e64859b105c1ad82cc9cef105c1af82cc99970f2c16d83570e8e0b7a5f2c46317c912b67428cca866712b41994e7585fa3d0a4ecc01913b1003e237800e9cbb13a46f74dfb834e37ea376c40d0dd933ae2318cea9cab07647794e3588023b826a7c4d91d051dfe2a7877e997b135c7544b158a6a3eaa3d7c5470f5d276600389d888f3135c58a428985120a4c1d34419869e16521f9c41901490d1e6e08479068d0c861f98320890f061c3108cbd00e2121c16e47018e02353a0e1c1c302cd363e2288d8e9c5f1d1c5b286e69c3b387423b4e2d8a660662715c2a71dcd37f66fe8c38810f04440434e29881a36ea382c45104f61c147d84e238a663c4a70dc4e31d2d332e6d180248af314cc0e78cca88b3114422c85789c2f15045bf4e0b9b8a1a926d5ce170ab9363e68b8dd49a8b16f40d04cd989ea3362672cce50ac63352625c6a518963882699c5351dd1186e061861a9a5b079472e4d258a6611446e287029a2f1c142384cfb82ba3492641c38719063952673c41b175d32f60c6818708c601c416e4cb7884e32dc1fc83f50206390265ac073084a32d465bc569027132d61fc83f51d3214942948ce7167a15dc79584d497d310942b74be7809e363c0d04be59d52135426e872897c710140668e4c97c314cc29a8a2482d3070c0b44bdf84523a2a262c2f3015613125eec4e51ced2f6e0618f4497b33eec05e421b84b6086a5ebc5350d163b943744bd59bf208225e9c2531e892f460888d16842313641084bcf827e07fa5e6c1e50cc12f2e0e78820973f108c1c68ef48933195c31984989727095c2948eee94d73efc51582a314d51486228853f0a412da620b84489683153420f48e9807a23a2069c0d301b204141fa45038a062d044324b679d260b6a5b2c1c31cf12d067b585030542215a281c5031ed52c7e7aa831b03a52be62a6857294df0d341844945806203d2093c1271cfa38a2441c0fd023d20ce0bc8d548c872dfc3218498898f131c2e7823c905f3b8c3d8c15105091e860a889348e9f078c70e46b782a215a44a0858b9e1a07f2138c2551afe162c13845e586b6179449b465189b62d7a310c01d04560632300c3011d0117ee25886b682db2e4c69b82e91a6505ae2fd816b16d205b465e416b82e205ac5b345fb996e2d940b78cb48bd7006400381568bab180423944f786be13da2cfc4e11b1516060aa8f048943220c229887e892715640e78e22891b3dfc246421d83ce089c10e42398a2e3ba2112cd451a5a08e4656421b83ce3adc112827d1c36086a1dec14f1e090cd648288f506be235a192c04b06aa3d62190c10514dd0c4608280da8617076413e42cf89c613a41b942cd85e63b2c78d42ad809e2e7a142c4e7091d0a0e29385250f2e07f414e883284f70dec7d1426999063c1212bc3011d1108660a781fc83b7007c6c182ad0f2d06ee26d84e9004906e602b834882c714d441740ff89da11544a240fb8376196435981da81d30d0c274865108060d2a046c0fb0119029e26f850a811b03a45eb8be70a0a03fc1a78be9011a00f471a8bd504323d5c18980a70ad60c9419a8be117ba130c14282f70bf6188427840ff814e2f9c5ef80ff01d214145f483730432095c0b183131fd22c7c0dc8bd50ad60c9419a8be117ba130c17282f70bd60b3212bc28705060c845f042519fee0dca0e9c1b90f4103fe5f3807101fe38bc07440ff9fd22c7c7f880fe826f06fc32c81b482471acc32c40a7826e2f4c2498be702462fa424b8bdf1e2a029c5f185051eae36ac1a781e104323a8a091cbe702461414074412389262f9c09181dd037a37b425e412383a62f9c128812317bd09465f38493097a02341288357175d094601e8073002e0b7209bc49317ce02340dd874f026e2f7c091850104a233ec5ae42519ede3adc3514137837604da108c45d091d058e2b584e903b904de09b816284030d4421f842c82c30c44185840307ed04e62b78523099904de0b0813702720ef20b0c01d05bd04b624b82cc8247124c0918bd303761a8c0ef81dd19f6139c25b822d17b1048e24b8be8811b0234074cbe3014f020404280e8811b3fac0468bdb01fa03fa046c12d011a2f4c1028123014e03fa091c08d17a608145f3806d0b3e17542c0812302de2f5c717826904ad048e0468bd3040a2f9c03681231c1601fc5e88bd517ae068c71541359ec6063a07dc08300fe03a67f78bce814f03ec07c8fed1795))) (q (q (ReplayFast.packedGroup 6 0x2cca1d2c56909990c5e21284f2859b150c51d40a39a8615c2031c22500c637cc0f6852d19b23c0c11780a3074e00d400f8b991d35028e1668225079637cc1ea83d70a5608bc66c8f031be215a42068401074a12240ab800b19962c9c1178e011e061a742958489014604fc29385711bc2024407e80bd122604342848377099e0c7442f8e91062d0c762518bc312f235aa18bc3170a7214f44184317862e167418e888b16421ae4412431d969e3d4420b8878862f21fc250888117822212166c22500c60f2c6f9852707ae07b4295852d045e38047818df1059a382404880fd062e0e9c2b4825d04be01cc7da84bf097a369416a8b38862f00d42428e9a859b37cc148c5270ae109e61bf895c844b018c1e58df307ae07b42968cd91e0608bc6f8814f02a2007c376822505120a4420782cd061612fc13c42cd8ad208bc2958e011e06382404880fd172e133409a8f9681fb383c07e80bc84f308bc6f88df303da018c66c8f03029e007c1128289081e100406c8317063a09f2112cdf30a5a07b4781822f02a20c5c29383d70a5637c425382cd1eaa06a421a86931cae09e411246939e0608bc6f9852703da383c70083cb017a041c2b84435881e318a166c22f1be614b4293852b07ae018c7818151094e3804593869d03da33640a783cb07aa37c476881171c1e244c2b8852d003e1bb45cb810d0a560b3426e84cd099e0c0c37d42cd8a5a007c376813f0a4e04d47cb8809053a3acc069856f082a0b342ce84770c5e18dc6f3862b086a222443a88631e3621f2166c88d113221ec42f8885059a21a22cec88710ae219443f887706b6376a253c4bf0976381c18540639be6149c1eb852b0a5a08bc7008df1002e018c0798ccb0eca0f243718f87094d166e01a8e9a863f29547b388c4863b3d541124135838204d218bc3d51be614b418b83a7080215a41e582070f2e242c1178df107ae14ac781831d02aa1d9c244805f1f42265c4d087d5134e26ac457835b082e013c18f8afd16d10c7e1bb8505050236fc612431d9be614b418b83a708020f2c103890b07ae3c0c09f81e3045e38046f8831d063e0d642cd89b5121e265c4d089a7135614cc151854306fe0b3423b8e0d137a18bc4dc8de7197a0bbc6be459b8b3616744d48ddb134916762ce8909133214f4694459d8a76376c694899a8b3726246ed898a863f08bc6f88df30a5a0c5c3cb81ed074e100406c820712160f5c781813f1c020c7c2cd8f4d120d166e1d384010796081c3cb8df100460d6c3e889991336105c2cd83e51b560b8c06f8c60863f26d44cb89a10faa0d6c151831f195e038c63444a38b3a128c5de431d86ee008c18e898506be265218ec35b06c2267a18bc90b045e37c470083171be6149c1eb8f0303da14ac2968cd9006a23a43778151115a1bb418e899713420d6c011837703b20c2c27185091c0e12ea18ec22f1be23c0c70086ef02a20a7409f8693120e0c744c74693921608bc6f88f0319b238046f9852d03da0c5c01a86ef115a1bb40a8829d027e243429e85590cee18ac6c9899d06b624dc7bf810d0d260dda486c90d1b2614ec1e589088ddf3c0c01a890b045e37c470083171be607b466c8d370dde22b600f80031a811bbe7818035053a37cc1eb852d045e37c437682b1133a2f64456898f136a0d6c3e985310ddd3506385801e9a6f3c0c66c80351c652f661178e01081e0f2c726811701ee3cc45ec4d298546364a485c22f1be2380448583d71e9a26c266cc1eb1be532ae6e08748995302547264c898a9e187c75085070ade099471c4c679a863a823c0c25516fe3ddc70242c58e320b143c04c6582161d1a1f7c5bf17d50a5e1f78355052d308e1798c6694fb1f044f0c1c7039e241240bc5330a6a2a92404cd83074d1ffe1bf89e0872b14bc1c9c3950726007a3fcccd9198d1fce4be8a0b04aa26fa3edc5291d451f0644d882b039a212a3dbc6d510120f5c3fc83d10ffe1fac60f86270a8a10cc655835906c21fcc40b84e10966203c3db82a51502182431a85710dae142c12987c103b21edc5d784151012189c3ed8cab0fe51f6e3ed85db1012377c3e08baf082a189c2748a7d038a073c40b850b06b210ca53ec7db0bb609b2534c2610ae1209e19e8eaa83e30c1c0f8482380de0c2235ecac505922bd22d1c9d10fde044452743f3875a0fca21fc43f06ed16460688305872a025a123c103048e3cda09bc0711e49049e50b8a69054a29f207dc06f06e903e64138823054a2082062cd671a5e130c6b040af8a4a148c1fb8569099d028e0168e9a813b096c5bc4079860a32d2011c0c5004607fc03c8d371c22308c03b8075174e02bc66a4023804634dc03cc1ff1c1e01fc5d340238046031470881fe804707fc611802300f234da011c5a3018a37c401181f903da395c6548e01032232240d581a3026e34a468880fd024e3502011cc651846008c2d18c89011203146f886bd1a6e03ec68880fd1a82028c2cc8591013a038c65480f91c8903f607e8279037a099c0f38551043d391674f81f88d7b01e461145a383fe383c05e40c5818a165e70781fe818b03147b78cd48b1f03bc07b84051529031605b80c481273cdc0498067080639d44a140c5816631945d3802103fe380406e8df11912022435e8117013a32a42c785970b4603146888e4500fe35047a08d36818b) (ReplayFast.packedGroup 6 0xbc679a852e84770bc43be84f0825b04b429285290a5a08ec23383df175e3aa45f286e71f360d9426e8de11d260f0c1ab87ae87bf08ec5f0887d047621e41ef8875087f289c5f0884f097210fc60f43df825a08ec233849510f20de45f087d1054e0f7c52e868f07390f7e15383df11591f463e88a3e892b08ec0968467092a3e2444048ad886a2902440cded175e37841da801913ad21e64c78879130d08ee11d82f1897e0bc2235cc211f390bc67f38ceb1b5e2f9211dc4f104760bc2233c525052e15ba11dc12d06f2313c233412d825a15a4235823b08c63aa46d78214847711ac5f0823b10fb261450d884d0972307c7288831839e369c12a8229123d08ee2358be10476261c513884f0972307c5c6843f8cfe170470a8229124108ee41882a7087e08ec522443f88d620c415382bb087e0f36520876b0c6e182c6ea8a2f079a0ddc51e835f11a510fe3c1883087bf0a9c15d84b907be10fc21d81471ac618241af86350ed6292a43cc2a7092f125c4c54831825a11ac4c78a3f06fa2f843e882ef0bdd1f461be8a530fa2272c2a2857104b624a40f285410ad23c646cc47d194a619fc2e084b910ae307c70a8229125111ae096856908d615342318ea90ae21d0e6d78e0688d713c409682f1096a0aec23382a719621f4441882a70e86030c235483194ca2dbc52e446b886a1fac205837714960d7c6b1412d97c204b41778daf10622d641848299042a11ac5088a0d06fa17be36a8d9c842b15142978b53042a37b2235cbe108d63e2445e8ded04a617bc43ac241138517be7a48a2a88d717bc235423b847629722f7c2a71f1217ba235cbe114ae3e2423588c490cb0a9c11d4831825a36bc4188a1d187214e44128a16906304b46d7877d104b12fc7f3477d8efa28fc51087d1948e2dbc520477d85e21e0c2334743854e125e4c8823b8ed63e0c31b412d97c204b47cd823b1f1212545088a0d1176285c3a18a1517c219a431a86a50a0512567cd8f89092e3e6c5f084950efa22f451386690c6a39ea3bec2a70e873c2c0a345ef886a3724463814310b112567cd8be1118a295c235c7a51396090611884b9183d08ee0968f9b09e23e6c15d849717c212d423382f109820df41538d2f07be32c46b08241047613546b3844f08d23f7c4f28d5f092a11ac7bd4241932e2dbc4c8412d848237b412086e7025a13c650e896d142d04b61208f890dce04b424bca3f144229040088434825b1b9c15d84b508ce04b4178ca2d12da289a096c72909820a9c6b083df1a3e0bc42b88d670a9e3cb46af8497025a11ae2f784f088cf1d1452c4241848215147c48f8484831d0c0e0825302ee2f841208f89030e04ec233846b147e28843cf8a4088d707040c3846b02760aec5f084b51f5e2d5429b85510ada0f7c063877d1242261c5128a27143e07942288b6c8f3f0a9c21a42419422261406182408efb0a9c3a2c96d14a51d0e0e082bb0ad613747d781871b6215b40048e4d0fca1f843f487df054e0f7e6b28d6107be32c23a0c2a71665164602f86bf006208420f9c1f3015216420f8c00304d20e1c06681f11dde2f8a39fc4030602095c7c983f88e7712f424546f3897a1bca063ca2d018e296239bc00307263af400f47318a463b4a392c0031c911c7636086f28e17073441046ef8ae23a842ba85270a46093419084cc8bbf177c3b146e588d23afa284c4d70a111b3626d8dee8d772ddc13745df8bbe161474e46758c4e341221ccdff08710d9623184dd09aa1ca45a9420385ca3472001c20300050b0e11782c280730bcc080400380062d1a006c3ff1f4d000e001800d023a19d41b240038d9a326c398800d00061aec39b800d045e14f41b2810d169e105401c81f88d9b05041e587308d771df4372403b807607f2356c1fd0a5a1e5a33ac22f001900f620b861a807300f401c8cdc8c273c5c01244a785ca33821f5c2a508a2345c5404221809e0682035c1e90e4901a6209856a80cf1dc40728b36807714b41d34037896e2bfa006c4a7044e129c001800d04661d12006c0030dca1c7403485570a7a00dc0068b7504421aec0068b7500d2088400180370dca14f42ac866f0cea18c42d8803b0e76019c0e280030d5a04fc0e98d77188a1cfc64a874080cf000c372853d0e3a00345ba85590cf2178c33785cb00d20884377403b82a2122c2958f06801b000c35680370dca1c743a186cd038e003429e871d007600e42ac8d07190e19e41028b22801b000c356871d0d9a14f42ab806b00ce00342ac86790bc6377c12982550e161b9c30984bb1f4e3f042ba8ea107d610b23a1c003006e1b9429e871d0aae138c22686bb8ab219bc33c86310b96178c35d86ef971e3c1438546bb80061c7409f81510e7612ec62287411bb23254638870a889b138c284403780061d0c372853d0aae1c7403480370d761ab425f81df039e2e74040844c8d77000c3a1871d00061b943568d85039e19bc33a86790b7216142f186bb1e0a332438546bb8e3a073c09f81510d9a068403d8d808d7302e479341b789d206da349cb4f1bd61e52347c60908a2324a2cec68f0f2d129e25380030dca080c5a3871d007200dc3cf80031be22d2438542038a8a0f643698202894f154435d44a19fb23b2222cc4631671115e22b845883e303342508ef903e21ea2250c52d0726061412744358a66)) (q (ReplayFast.packedGroup 6 0x23046d187e48c9322746d187c68ac73f0c4cb451f80722964359851d9e9a24a201cc03917c208b2168c143109d08b67cf8a2c807300e41688a3f148e290c7a68925045a1d42168cbe1002200e4041812d08ce298c3a8813f13a6159c2e9851d05a224c228ec1e504aa35fc74b8f6702ee030c46687f109d201540da446797c23e7a1f0c5851f9e13e21d9c077033904b67d08a588203073c42b408397c2020a01ccbe100723e7c523403986fa2f8400880390106136c08085510cd2159c31a85d307663e8452f84631d52133c17781771b3a10542bb8253047a1474355812c8767020c08086690c6a3c8c116c13f05a104b60f181fc82030df426d81010bfa159c33785d3025a08b46c289d2845b35fc0bb8f4d1faa297a096c5670ba624ac498854d08c63aa426782ef02ee367420a857704a630e428c823c82030df4228810103ca392a080c96d1261020e7cf8996807328fc52c803914a6136c75482ef06fa1d1c20a8e5f07c100e64b68a5880232f8401c80110a8a020c233812d143228444c28a0d142a040410d891e82030df408086e5142d040632481010a8237b41298562825b004401c808308ce2f840968a21130e289451486b300061cbc490822d06cb0dfc1b28a1e873b0ee4254422d80060bcc3978101076504b600880390106119c2a28be10a3e086c001839d045a1cd415389250dca2904096875386f628bc1b2c77f18cd08b6153836510b61d4c496822d04b60c2c3a6814311911d4e1be812d14b61b962588c348a3f151451f898f14aa0df4179851f02021acc494451f84622e8a080c4550201119e2a284d71f0215c45d7843f014231f41a883cc8107004401c8be1010628445068a1506fa147c50c8baf0dca119c2a58a168e331a940a181c707df0fbc31c46e5930a151448f86d3142e12c47178f6b09520d5c1dc8b668da70794367451f8a8a15c45d7810b087e070413380030a8a1cac26b8baf0ae2042c21f81c11f6a3d545ef44678cce18b4791813f17bd0f7e001841f1c722cfa050c1c1027a119c7c24083802200e45f08083144228940508a2907be0dfc1e88a1e8767289c2fd874709c6105445e821f87c21d4c348410183ca150436a8e8c8143261c2a284950ae22ebc5138253021610fc0bb81c11ee2099c050851f1ec902865d784150a8a15c41298f6503c61464114821f01420eec50f83b30c1e18c462a8f228107004401c8be10106040231bc14310a5020e04187831486125e1538d72873b262c1b2899281070a9c2a284d7092a15c45d78253021610fc0bb81c104ce125c041862f0c6e384c305823d0a3e0e72041cfb1089e020c2664101947e0df40808747092a10546cf8a54820328fc1be810107be2952080ca53147e040429f868f87a228ca080cbaf082a15142b8810b06fa3bfc080443f9d021b9448c410184a6263c494826703ca070421f844f1231004600881008ac7114c31f85cd0ac6130c11e464983ca1acc48f45638c7e15fc324862f1c6e31140bb8179027e395445d44f1897610da24ac6e70a9a118c24a8cbc887f18fc74685cd05de08f40bb8e80820b135c2318cbd19e636bc0828308851b0794498412d88a207942a08fde820b007462e4011820a28fc5108a47002237f2082cbe1025a04143c18a29145a0bcc342861d051a289c3a3841507c2145c61c42c585e60b12082c10500722f8421f8a2d0ace174c1468a270e8e32f43738c95082a0bbc12981771b3a147c11e44959b5e119c703443f8f0604b221bc00309ae141c2848f810272133473885230ae104b6082803917c2289452c837d025a29541798ce31b3e10543a38a530a7211547278b30825b29641be84d7051a294c3a38cbd0dce1054177825307c21d5c75c41058072263c4cb898b130e0df4153810513261b444c341059316261c0a3860b0cee38146c28991120e15342318cbd0107079c233852e8073041401c8083130a286450a812d13821d4409f823103fd0f3600180a2825b285450d8be10ea204fc0968c1f10622132096c56303fd020e0828be1087e020c51080110259046e1bd8c74810710fc0828039079a2f8424a8365145613c44e186690cfe1a142c28de70c563b045d780bf018610543f0811b14460d7c7398083086d13c61b282f30cfe19a46f38585175e10546bd8a1f0ca6074651181d11ce5125621f81051452316c613443f820a00e45f08a2514aa28fc1be83df8daa367a1e6c993131e261c4c583658daa19f201cc03902033e8450e4039820a2f8401c8a21145228b41798101144e153433f8de70ade10546bd8a1f1456288451482f30ade194c7ba837714460d7c25f8d7082030404515412d9ae6290a01ccbe1020a00e41b2812c87871b4c33e436597c219a433386350ce20a9c38c8fb11dbe298a11dc6d1139d04b60968a548237102c08d80f0825b28fc1be8d9f082a1d1a01cc039054e04b45238027148104b61be88650da2296a01cca3f14aa296452b803914a504165f0812d047604141b28a0d142a285c0018a11017e011c33481630c6a10547918777027e2a54003801b12690d9611d83c306ca270c61a812d0476041425c4365878604b411d8105087e0d921e1c12d0476041415d83c3054e0f7c1e68a4487bf1e0c1e1c12d047602fc51f86d502c50d96096823b020a21e44c241058a8a2ebc231815f020a) (ReplayFast.packedGroup 6 0x18b47d845d18cce30e431685150a7a3ec448f422d97c208b409685d10c4a18dc5328a6b1bf918de0088be10cce181c2338a1d018e29441c0835f04f60bbc51d89150f221fc2312c9c108d6274a2e8c12d17c23e7c008841b018e10d42bfc74714bd0d963898928810700441b2821b06ca020c2bf8987131e0aec4c282a70a8a20e41188c1f0d6615c42588907132205747e58d0a8aff263c1b2808317c200442bf898500061c3427085fb132239743c188388aff261c4bf8ce7131a2ebc6108627082a108c68289890f9e0dec20286d11e2e264a28fc37b0da10d96041898f002226544c38365130a37bc72e84db1156264c41c83b382861d421b2cce7131a0b561538f090c4e1b5437a421b89c237ba01cc1e716cd00460018be100220b542708039076639bc3598fe30bf6147c10d8a21144a1f844908a2706ca1eda10dc51f00220b5401c83b317c2086a28fc51f130d086e2a284e11b42167c2e8821b000608c460f84b10a8a0f242b882530afe24944298a4103ca15043a984510cbe18d43528689118115fe1188c1f0962167c2708da10afe292c49587eb0fae3a922bfc37d0462167c2708da108a2189433080c30afe249c1e88637124622746cb877b0d49198622884e11b421f1c2a08bcd0b862dfa312c7b3105a030c2bfc1e50a821aaa28fc2d500720ecc0088be1131e262c00184e10e1a17ec4c8845106fa151441c82310d66241c2a0851f11561a943178f730afd147e001870d0ae2097412f84e103b23ed21d9c03900220b545f083b31442261c51289c30006138439785fb144e213c28f8e0b117909ae129826a8c37105c31243b38c360ecc01c801105aa13845f086610e261a523f2c1c717ad1f5e1e8841714691a563f38695138e1f9451e8a4110a624940888f1c8eaf05745ea469586fa1d5c34a89cd12221f5c3dbc4510a821b5430a46958d2a1eda3f3c00317f217ea3dbca4b12563d7c3f5469586fa11443db80c30fce249c1e886950c491f9e0f285410fc7394c74b47b78f661f1c0f285410cf63852330c00309c21c344c7898b12fe26343e785fb1322198477f89068f07382c455466188a204441be854107a2262476386270cc21cd60f18df48d1f149c29581eb0ae2378448c4689845e18de0018f8703b213841858d4306d6142a30dc0111cde0b520c7c18f0bdf07042b84563800612ec3a386e7197a32541aa8fdc886f138421b83230a0d0ece16a859f00210c7e2318cf085ab00445f0803907660b544c38a210a8a1acc2b8892104a6079418f88bd0cfe3d9c7098a291e8a3a1406187e0863f15142b882530d6624846d1856285ab2f84008803907660b5439a85450462086c2b8825304be0c7c1e8868f0bde23044928a2f03ca0dec2a186371b321a84521844f0f0629022f7c54507b20f442b8825306fa186c0f2868909b617bc3f187e7082e150c6ce86a10bfa0bbc75487b68c37186c3e3463782f208f42e6862d0c6e3112355c63f0b9a3d12344c1e50d561efc34f87ec863f15142b8821b12520c7c1ec85d0863f079412984110d120c7a39ac98f13160df439a87cf07a20f644c4883113191cd62a2857104be1a3e20881171be63cd407842d5802200e41d988750a8a08c460f868f0e6a0b52347c4e91b162f841be868f07a21acc30dc6ab0c36249c34ac41712451a3e1188c1f1b46151434a82d58972000c2b881f903fe14b4295814f129a350c16a8e068ba3151451f87e914920df43598571018624a412985d1082e1a3a43ac4e91b1626344c5837d131e368c3e783d1131220c620b81630d8a037c69943b380720ecc51589c30022261c5108be10a3e22f43d289c28a3f368c3f0867f0186384c74b8eff12410ece01c801117c20ecc28f478389b63aa46e08cf08d57030c33f861b1c2620c21d9c6ab076628fc52289c711821e0c492886584aa3d223c1c1cd03ce08a43c187e50dfe189c5d784151a0a0f6451e47839b4207dc26d813f148619261f78c4487671e0c1d989d111963bfc49782551c86298426d8da10fde17be36a8ea487670ecc1be867f1c2621941d9837d0c9219fc70981e50f7e1f5c2f7869f1afe0bbc3f6817709b61342324c3b303ca0df46d084db0c9222c434f89ce8c9309547a488c90ea204fc47543b386fa0ecc36a861a87673bfc2fe85db0cd216f448886490f8e07346d084db1bda24b41298179076635223c1ca570efb272c3d288c48d5706442748d8b0f0629144e386ab147a04443be47d184aa2e523bec77d10a51e0e2748d8b1b461e0c4e887ef149e030c1e88625082e28e23c1c37d1b4619fc3c18e130fa22196061861b10633b947a247d18fae1ecc3c4c255088d1e0e2748d8b03223bfc4888649124e20b4088877d839e2f5a3abc9cb0fd2292406183d10c4a105c519451f932a25fc2fe85db0a3e1e94455451f89d2368c6c587cf131a04443c48838807300e428f86e5945a1acc7a689208ac734b43f0451f8072004428f856308ce291c1be8be10d6624c40f28757119a1df452886850ace1a7c30e85d314c6136c6d087f10186186c6cb8f45082a1b9451d477d97c21acc4988757119a0df4204856b09b6298c2298179059a094c16142cd83ca08f42e6863f0ca60b3234fc4531ece1a7c6cc475789d2368c6c587f114a2030c0b18567082a105c2e98bd314751b962a78c1c8d57))))) (q (q (q (ReplayFast.packedGroup 6 0x31347f283650cce19fc3038e13059a27145078a37058e2142166c27b1dfe27041668a1880f3000c5f08011010603e401c8405045a313426b8f811fca01e42fd82f986ca199c316860705f21a94281876a86cb22ec46788be858f050c0e383ef0bc108b662689cb118a3c5c52a81790cfe384c6bf83648397108c3a3823c8073004407c821b007104f60018f810602180403c8cb702fe32d203cc4e106021804328813d0a4617ba01cc01117c200e433386711fca28b42ae8a1e807300447f28079045a00e203cc1cb007203e40088f811fca01e416383da873f3aa423182d19b8212aa163c0031f02106c45241cb800600e400881cb0a9e108c667877f1879072e00880f90072072c116c08317c2085435985d11476298c163893106f6114c30581e50a86199210aca59028228ca0e5c4051e2d00e60088be103960854116803905a2108c3a38be10cce19c41cf83e397c2031c6b98a62873f38142358a1685a317f431386670c0e19c41638e0505f21d1c20a853705a20e6e1538f791a0a1f7a01ccbe1002203e40e58215045a3e0403c803885a3199c5db86070a2e30e416340399fca135c16880390ccd01e6001807100de01e201cc60700720b1e50e827b147500e630386711b0a3814163855100720c7c17cca1704f628d216ac5750ade1494291855107ee3cac48c42d189ae31341688575027215bc1f680af02fe0e6c1c185630a0d0b4662683e9197a13c2116ca59028228cc21187470e8908560e580f9010600445f0841b07fe04043a3823d189a08b410a423d8a9e1c3a116c41b0e8e0404330822c842b0ffc20d8a5514a6231422a81791dfa0bbc76e8ed2839700447f283db042a03e4008841b0e8e072c202808317c21c4c6268653045b08b4333867f0c0e384c29b823d059b05e46bf82c7923e09ec491423d943209ec51b422d919a231c5d6889c842b072c5f089cb14aa19fc7098011080a03e40418713189a24a469588c4839700442028f1701f1040620d8ed30e6215d4292855112323cac76740f9810600441168101080603e451282c71b76339c45e81cb042a28a416887508397100c6dd88bd1d0a28a40bc854504621acc2b8892104a6079411e85cd03fe18b40e542c781f228ac080822d00222f844e187a51cba22f210ac4030602136c7548a27086a0a746ee821501f6109474c82f884af232445f889d08a60dec0f28f3a842b0dd46ee41d1817e183207cc003045a004408080f919ce15141188c1f073e2ebc21280a2839704fc62240f9820208b400881d101f208544e88a4f0b46397446581cb17ad0856080801117c208544e585670cd216fc31a8e5d116221040a18de50ea211cc0bb89cf089e095a10ac22d17c21e945f0822d03a203e410a82c70f7e04445e58bd6858f1e9446142158022397408040f98202020c5f08da301f227444658da10e26136c4978e4314c103e6116810101062f8410a80f90ace16fc6d188b11b42136c42089cf028605e46f240f997c20044041822d020203e47f28ded04a6368c45f8da11bea136c0f18f67146d08fe228853f07c503e60e8822d17c204046d1823306f62edc07c8ded04a62ebc20a85670b7e17f431385db1b4608fc0e68d49021a0bb40268bcf034108fe461843309ea369a07ccbe10bfa19542e384f9039e03e210acda30ef904065f081d1020228345118eeb047e1054224410183a204041168011047e105421184250a2a0854001872b0a8a028a10ac415054e308430782cd14720dec13d86d10c12298431a8fb10ed6113c7b48a5d058e2d4c2bf8214859b3084313860f054e10542a282d5059a28c4304837b0c6a1b447d8876b149a113c7b48a4b058e37b45a98e070aff0a5c5f2451597c2295c50a83d3149107461ec822c820308b40088be1020207445158a1b0cce181c13d8a3908462eba0e8c01117c208fc20d85fd0caa14540e84537938209ec4e245158202004411f841b084610545f086670c0e17f431382cd142610cc04286e8859b09ec37a8a3083a328340e889c2851b3de46b98a4c847f2ebc1164239854e0dec63a89ce820308b45f089cb142a295c2fe865507b229240808e72845b020c0088be1025a08b42018515145a08e411f84150836108c5288a3b06f617f45db8627053a10cc1ac8ddd14c636ec46686b3051a1a7a11fc7111262079451684031b7623341668a3b06f6150c350857e8473299451689d3047229442fe86670ace189c30385bf047e10542118a3b0dd210cc6828dd5021a0d643f8829d05da3774793804d14c623340bc8ed4859b100c1c68b9f07ea298c17781790f1d08fe11f8713126108fe33f8e130806079474b8d7f017e05dc30683f7172628ec1bc86d914c508e64e98a2d08360b343f886ff0cfe197c2ed8e130a6e14642b98253047e08e472e80df1a922332166ca2d0e26274c49882551b4623343448a63059a0dec3298a3a8d13106c20183010e623bd41fc82570a4a3cac2b942cd88a605e4166465f93a6199c33f8e130cbe24c4330c5511da5197e0f28e971afe02fc0bb8ecf17260de453184530c7d189672e88c28a2b3f0c096422d845a1b9415d862506ee145431bca1d14ca031c528835f1f891456116812d00222f842e88c390cce1c4428a853b0c5a108c7d88a0e8c4b0044116841b0e2204b45f085d1143a031c5db86670a36) (q (ReplayFast.packedGroup 6 0x272c03c801103d2089c2f389cf0b4a100c270820f03d2151430f85370ae21dfc12b4227813a272c4208be113820a9c11388b1189e199c1d081430c5a1be2113c09d1382004403c800f139615741e889c5044e08e22aec09d13a6272c008855d0dfe19ba2aece051b0a273439089108a6f151430f8f81044e15c45d782650a6d154666689288a9704445dc4537885a2d7423a409d83960272001c00310110e5600183948727000c1c9451d8006322228ac0030fb50896001822480c7000c031450d80061e82281c0030d6d13c6001882e864b000c19242238006088a240c003090113be00189468993000c633449780063cca249c0031d65076e00181da88eb000c7da446b80063b8a233c0030eb910ce00186fc884f000c6a14409800625321fcc00318d90fde001895087df000c54743e38006301a1cdc00312850d9600189408553000c154432180061e6a17cc00312690b3600184ee851b000c5dd426b80061bea130c0031e71095e00187548477000c76b422d80063692039c00300e5007e001801e843b000c6c141598306087204ec09d0022003c25681590a9e2f841168a510fe204442fe86e90bb6105462c8572845b0044007809d095a2f8433385fd0ce2189c6c28e0504ae10541168d050f8e1c843f5422d924e1c84525409d801e056403c801117c208b404e823b0cce159c2fe86710b52189c13088cd14a2287406387f11736323c6278c271a0a0bbc05f8379186e291a130c54f1c0a361412b841508460e6c6138a691249095e3a38b3d125508ee6268fe508250276008854f17c2296452487e9022202743a38b3d14a624a429c8692845b00440ac874b045a031c6138a46845b08b40088be10ed2174211ac0ef049215c2116c01114b21da428e4227927a060c29585231d02093c190856e82b30f6c007c3d9001d00e6323863c801f01e4008800f1396167c4e082a7079e271429b8d8f0c0627346f3854d0e8e1b9c30f8ed3082a09844e38f1b020a273a007c00f007201e40088be10b3e0aec0ac87f1143a031c6f88f05044e04fc42f822d07fe291c11a854d0e8e187c20a81050cfa298a11ac85f1262297c25d869d02ba347a116cc4d0ad63c5c4668f4b14c6071c2298474843b10fc2b741598b3e0f3c333878b141e0a9c782813f1b91003e01c80790022102c0948f17001d00e652c8be1079e00e203cc079138600446fb8a2b144a28b4008871312423c1425f884f0a7a04fc5e28d950926289c229815919d628a2107c1e904ca2df43bb407980f2072e6fb8010814711a47c6407997c201e47cf89d280f308740e5820f014601e40088be108ce299452887f11806176c2b381110a9e1e443748415045a04440f48763119a13a45c4818302ee2fdc531422d89ea09ac2bb421d94b201e40088be10cce19c46c2892904c20872107c0a3002212b40e5c0a305760ddc233863681f329241078a1481470f3c03cc07907b5020e0888ec70f1618a203cc08300222f8420480790146283c1b282a701f1028e0418409002201e45f08b430396031c21a80a314bd08a60888eba841f0d7c3278856810700445f080790106083c7e18a3a841f07a46dd86670bfa159c2ed85bf0f1629944e988cd039a1d8c03b8afb03f9075e20d8ef483972f845a183e2810701e40418a3b08d6283a093cdbb1d0a003a07cc0a3166628d2041c079002207a404140a383d215345a08b671049020e04181411439020e153827b0c1218d470e407997c2296401ccb431465004603c86b30006004407c803900f215145f48fe3014501e604189c300f21f8401c801117c2339c51181111d29020e01c83d10022072c20181d7007203e45f0822d06ca004407c803903ae072c1ff840305f208b41bd823b06f600e40418be107de199c5db85c5054e049c70a8eff123d072e03c80110396075c041807901f2004401c854517d22f8411a8ce7051a0b342708e7505b6083c11489c5146e214451a87191cba22fa107c4b10dce1f9c254820f183d08a61bd84e10452273c42089cd08a631d414e8e5d116205e40a186a50c5e18e431d85bf0992067c1778ee08453199c31683ef07ee08a43f58c4d02221f94463422988a6199c1bd862d0a7e1a946cc875103c604fc62681fb0452095a1fbca5b189a1a9446443ef86f6216c42c84530a7e36640f182330b5e07ea166cbe1002203e401c81d7046a339c17c82cd06cb283c24b8a3685f31d1c25886e7084e152c1338e2f037a12a4731850c847708ec4e042cd86f62f843338bb70c5a0a9c28181270d4a313445d428d8006272439c8a4d051a13842fd8a4b10aa1c6431242c788363b3c44f83f8846b000c0eb807901f2004401c84d71f0204f42fd8be1189a0be20ebc079007200445f089cb0fd20f6452481d71466108c3bb82531729075e00180f900721cf40eb85690bf6294c5f0837b0a7e08d452a84550e6a366211ac0f90072075c008822d8a8a15c45d7842707d23a040e08eff04cd075e4e580f9007201e41ec8a490fd2044462688570fca231204ec4150dd101e607c8011007215145f4808317c210146268079144a02742028c4d117a270c2b385bf1e2e28a44278143013f071c5f5407981f200e40088405189a15145f48079013b08d404f809d000608d408b809f04be075a03cc0f900720044202808317c208b403c8e6f080a) (ReplayFast.packedGroup 6 0x86628186e302a208647838b9905720e6a146c245045a0a32279c38713b613ca162c2a7058909b66ef8b5104d913c615884f086f30de4767459d829a07f2158c59d1f2a0ac41f1463185620e6a2cdce09037e3b22286c3ff189913c60ff859b0b3911b62368b5483a3100c0e841db8856076a10cc64b09e20a14295821889231b8c2738cc109220ae428642598a5a18c20ddc2590375049e20881268b4714e43c0428d848a0a321b2c3650439154629385a2843b3e5410e43338666119a298c4031ce9117e00d89d8848b117c2a842178a62205a09ac2450269024610b809087130e2437644878e52121a321c5410c85196e6458cf88a4314cc29045038dc6140a278c6e309e10f8e1f181fe86cb3e541b2464f9aca35b41728bc68aa7154c295864f0735168e29685a31d9d109e037842688431534210465184322342210c2230841193e16b84aa8c6f14b43768631969a0e6a317c26516fa2be2314c7ff13bd18962b48ca90a5d184e2a68394843b1ab43cb8155043906a60d4805a8c1f0d443a3423b83d208ea240c4e309023952306c1a31d9108ee11d81a318ad065e5ff8bed032e3242300c45505e603e22fdc4230add145e28b8c388bc314ec61c45178a2e14f429c89490bc224ea2f3c2651a711786627896a8a7714e429d412d86fa04b2123c24703f1175e1538b148bab030c71f45d182221a2a07cc1e501f116be0888e208a7714ec29e89568b5312040d8421d829a08722d1c41b048e15ca2c1ced301b515fe2728dee8aef2c9c166455f872208b223fc1e5004d0e0e23f83828aa30abc2eb44f5806203da1d1c4e711e50e0e1d1852e823f0e0c08f4481972e06ca232c36b00e51116037811e887f1ba46f5868a885300740058156870b0e141e244278f263d1c2794421843a14ba1f2c3870a5d0e9e25484a506ae11921d0c569088a141a1c5c4e117610c160658304862f0e3c24042d185a23aa2013c179004d028626b80a10ae1096e3a3825b0dcd00460e0843e801f003c1eb8010842b135c377420f882e0dfc30a40f982f22c0a055c0c306fe02aa008c0f90021009e179837f01862d141f340118022085452c853313a6009c00781e903fa04fc1ea831714a21fc45ca866904a618d43738f2314bd0046008821514b2009c00789d30a66083c3f889970cfe384c1c588cd0fe214cc52885fd0bb6274c088875e8717138c38986c112623d0c523420f932e103c70d87131e2e2334498820f17f6298a18bce1b081e184a141c0c307c90856007871307963d82055c0ab0d210286050843e804f003c03180268283030c1bf8ce2825b030c6c44027801e009c1eb89d307960502013c00f07ae003c1e58215001e0f541e58027025a14cc7cf86850bfa19a45288a3b0c56176c0888ebb0f221ba43b182751d8e287420a88cd038a13d452384e9070e3bd41414027804e3e843f841cb8a9a088c297412d839604b20a0c14113890a0e4ac8a6284b7042c677826680770e9c01d838b0712053c0a4801e847b108c11e420f932e274c12a893083e307fc0fc814f0a5a1bb420441db885201ca0ddc25b16f2109a06dca9501b610842b94027804e03e6031800e804f009c6fb800f004e07c407c83d5004a15dc1e5840f0376274c4e289c9138e14ec20b8559169e19bc0868617116906ee07c8027001e0f540f881bb004a15dc1e5820f0a66076c5288a3b148e0dfc20b86671b3a18b41778ea914be25cc78241db897e076a107ca59041e02fc7a6855083e3003c1e581f1042b29940a08a3883e3009c07c800f07aa009420786c9079608544e489d3138a27047768ddb03e2271a10ac027001e0f2c07c83d5042a14cc25f81db143a294453e8f7c83b7003c782813f1be20f54012840f0abe2f1433c85e3017203dc0188dfb1c7a3b246758253118e377c42c40f9804e03e4532800f0506295a07cc00f004e0f541e5840f01f227244e989c50a761564337861703b6015478080f511b2271a0edc9c1062e3bb46ed89c681f3003c01380f9081e015407a80c90d920ef4782814903b503e60078027062e003c1ea83cb01f228745288a4714760d7c66f8d5705e602fc77d8a6281f3003c1ea80f90507157c337863105050c5e20780cd0b060c5c7c487228507103c36481e9077a3c1414183a10292087207cc0f914b115de18085828abb14cc4324027804e072e1eb800e804f003c7ca800f0396103c013852d02be33dc0fc4027801e072c20a8011081e0e9c73385770a661c4c013899713a62994528893104aa0f4c50e855d1e922332013c00f081e1c4c1d3829d0abe009c33786310b960a0c23b83a1027e07fc67b84bf017e2c9c49589911d2e27322bbc1cb001e103c20a8011131e296452b89cb1492157c33786770b9618ac37a8a15169a1bb41cd81f90e2633dc49480bf1d2d158e02a88f68abb3c9c02a810d01ea02fc2e4453782f23262107c20f14b113260fa859a8743103c1d381fd03f20a3c6e1803511c6055c02a82be8397072c0074257806a238c0ff41cb881e15ac2b785250a4e0e9c0fe81f90cb6238a008c3d5001f00440078f0f039508e606a85eb1e09089e3bf84c8841f292451983e5147d072e008800f12660f6c008800f04b20b0a007c1cb001d02762288079809e1752007c011001e28b45f08e191b0a38144908721144d003e2ae800f013a))) (q (q (ReplayFast.packedGroup 6 0x89a123c3b906a638d208ec247113100d601a811c86bb2d547c6855e85cb217c4b6885880cf019c5a54195829a116c18b408d832a1ad41728bf5011a0d740708c3a862f2ca418b801e86bb311c1728c4886b712ec1bb86b686830d0478a831c85c70b8c1ad836110cd0b8e445835d10c504d61718135012513565328a1d06be2942269c2db06ae1d1a09ac1170269024e031809289933704602831c857f32e415f41dd89b60772192c377064912060df860485cf0b9c5c04349965603ca0fbc325001d0776206834881270b8c0494123992a181425d4093812607dc0ee8f0307b23c5c26b8df51bee14ac26684cf02463d5428543b189fe09aa0fbc1f71e050b9e68682e71a2109f63d9884f10422134118c53517cd07de18d823103ed09ae26784d100961c92118c1351fc204d41d8823104fa024c135814d02a211ec2418de1099d09ae2b083b1012612e4231823104fa1acc6fa852d0c12183c13584dd029e16a461984d305fe0e6a1d8c0931eaa181425f86b31bea1964295860509aa3f3425c432389ba133a185c15d032d0b0e22a81e50d01024e1178597012607de11781f90a4e09dc0eecfe1026b08bc308827e82470c8c6424093845e165c11781350aaa08bc09181f7012614042b58527026a0f6c21d856e824704d41178555026a08bc0918e011be207e40f6855705860f6a0ddc3b119a904d611781ff012612cc258822f0ac204d46fa8e9b0992002c16f81dd04fa003c0dd856f06a209020eec093096604d41178df70ac21acc0ee85eb0aae15c209ac22f01260764271830b1bea04d4626848103660ce463e42e3845e165a049c22f03fe383c049420384060b8a08ec8db0581024e117811d0125155e08380fc83bb1964704827c8127024c11781ff1c1e07722aacfb307b50de627684f8823b155c1ed82c3023a18420eec1dd0aae3f8435c40c58aaa031417283788d730774117855707b6184416146b7863a003a353c5351d75190e1a783748517124c145814d05810b8e5c38b8305c62e12308c1f9012202f219ec33d1f2d183e70485471d36002c3d786098e8e0d5c703420384060ba41738d188407080c6914603806a07fa2aacbbf1722130c5e443a790f60b2444a43799ade35a42618d30864b35645d582e91a9509063808241198a2e9a175c6ff0d4d0a6e5d58d5905ce354212fc52b0535091e43482f3110907760ee83d9058608bc7d9811d04be091c3f8425f8586097c117831b1c8a1acc17583d91f660c941bc854d0e8e10ec2b58fcb074e120c0ff437987b208bc08e8fb305860de4123880286f30f64117811d1f660b0c175831b0d66097c722832502b61acc18d822f06f20dec2aa87cd0faa20643fb854303ca11541508b148aab08bc1234379955629b427682c906ba35746a98f571ab50c9612f832516820de43bc89a7086612fc2d68f9911cd0de612983788a3705e447043798a9a1d1c769841506f20dec39984f7902626d44b88ea5159d0de610b87fd154a268c4a78a9908a6150c0998614864b12d465683251526269c55e880301861ccc1bc8ab4864b1b2c5558c7715d50bae1ec82c3045e3ecc08e8247103d07760ee83da84bb183c1ba41dd8d660772120cca105c62e820eec2eb0a8a15bc1178c1f063615147978241079215c412e832503ba0a02192c22f03f207fc19284f689331154276864283bb12640ee44f78a5a14ac0f68bfd0459126618d822f0ece304c273815102a60af44138cfc85d708bc2a2874703f214b429582eb06ae0b6c00b83cc87630ba466842eb9c0e15c2049c063045e024c1758aaf0a6a0ec45318af7079e2b9c1b0889903fe05446f489028763024c40e822f07b604747d982c3048f07fc1238e1117e10bae0498a63155e11c4577409387ae08bc60f8093001e1acc04984b907b215841e8822f1bee07e40ff852d0a5604fc175802307622b9440d8ac1112e2bb455689bb19b60a945408a870c12180c31a8de70dae365c4808e5d15a50ec61b08ab7153a2b6c1b1c2a50e3e2a02175c37500e20d3c3b284aa81270f4411784af0d66024c3f68a37145229844968a5b10b614d41bd854302ba07e40ff81e3027e12140a8869d1a1623246288d9903922f9c04d809908ad024e25783d907a208bc04987cb1016206c40087fb0f7220542a1836105920bac14e82a10ece1fd43e184e51bde072440284fd082e195c30883b0812712bc1ec83d1045e37dc0fc81ff079214b429581ed090a0554241869d045a15ac24c802301260d8c572409387920d841ae888915c2259c4d78a7902ba37bc0498c9d01862b2224cc3771a760c8c14d44718a6a19a431a82a508e2146c5db42b3893213da0a5c3770045000e2aa8c15056610342728b9912a600c4001814b00ad1aae3ec80c313e513ce1c384f305160fea136c25504d905ce09f81728d3f391c5c0415382a213a40fe81530a5638c20a9c1510dc607f417c852b02a5162e0a3829d0b15164e0ae8c10811709545c58960805330c40a38e1f0052022c2c9469582323c9a309c45b0c251a4e29581ed03d6123c15782b7003d04960928eb488bf149c09a85708533117c1c987a91b360e5414c801e8d130acc0a68155000519f67ca838904b21ae40fc4671835e238a332c29d0f2519862a685510a5d18a636e86288cbf114c7ef464b82a23c12281c2b30f25) (ReplayFast.packedGroup 6 0x274a25ac2a7127d09f615d8377096a0bfc6b18d75079a207c13e8a8a8e7b19fc1ad8e1308d21bc428d4027804e26e239cc9b910322afc5688977150a11fc47f4737930226b408887d28e6b26e44d389a1136a1c144d1472f957e2aac13d8a848e5726e440c8ad11e8625da024c049151508fe0f2823e8e53280c4da881312e22b3c6968721936a09544b8471f95de2bc457584771aa91c6e1bb82408bcb04442f2471794062bbc4da89711c8623ea23bc47715dd1be637c81ef15861c5c4ae470f8e1e25c2213c3870802109c3c9471791ce34ac4d3471194fe2bbc4da881312e22b3c47d847f1579009e40c8abf15a22a1401388fe8e1f2bbc4da8d2b11f5157e52f88cd145a298c276855e8e1b0aec00784b505fe0fac6358cb101c630aa383ca03140e27744f8870513d11b7e10b8dc687d7206440187fd07d6204a192ca7f136a204c4b88adf159e23ec02783248d531eac354871b0dbe1d6c38b878488db1e9c33f4391872211b2105c66302061fca009c01304151c0629a8b9484172de4354871b04161c1a348c90f12e222a44b1869112f51bf64a78a9915262aac55289a30df204cc37dc1e50ba61482300c8b9123a281c4ee89e9130618a44fb8a090a8214d430046f9929e2abc4708d2b13451bd64be8905137e34ac57b46818836228429685270d01175e228837b0bad05a60b485708ddf148c48c46ed91721f7448e89dd13e2260c4fb847f14111106220856e8dcb1f1440e88190eb2204a36ecaf7151625f45628905103e2b5c23f89be898b13b42624433886a10ca36cc7cd12c625dc4bd804f05e630b236ac5330ace19a42e9863508d21c0c7b1845315e515565058a030aaa281a365caf71de62bc235cc5ad0ae11ade5678813136a3d644b846b582f209c2359c9b104aa25a2340c5831d9d0cd67c585c70669188e6f085708273159c2df85d31daa22bc6bf88a88207159c33185e30ec622bc12a88a881fb1fcc07e400b8016148c3118139099e19ac2ba40d781ae040c7fa466b9bc20704133801d10450c0e18184cc8cb315c473c856e8c870ae46a346318a4e13342a88f8f0add188e75f84cc8c433e3c2ba428b89ae0a2c050850b0a462b1c48c461184ca09821b5c36f06d6183c48c85230ae23f4c2b7460f9ea637840368f1085170284537828a822b371408a46098c4619fa29cc5391871169e74b85a71afd17d612a89648b6b26b43e98d05130108f6200823c8a7b153c7f280a1814215ba0ebc41b0e62075c39f8e408a7314e429e8fc312d516ae20d83ff05b21cda2d3c177017e2e4a14acf151c6a279414a8f2c894f2d5c62982e9094d1586036818918ad157e29a85c68aaf268c5c7894e8aab28243ac88b88aa717f42b385db0ba62e3a28dcaaf11c2268c4a78d2b13d114065788f49140513de0e68c9889ab1f1440f857d0fb9109e2138e82890f34ec28342b9857218c223bc9b502f223ea213ccc30b6a109c39144699342277449f88d71a562a22219cef315e50ff6557851b1345097e296825e81e711a431080f2879b2a84558835f14d90c9606185a685ff0bfc1928aa487933a5c54c83a581861ff2145c52305150d6e5578a89119e2b0a1a4c4db09990c9615082a514fd0bfe15182a514d90b961d280d285bb35d426a42d987fe2dc2169c451053505860f4839b0c42058214dc53316b506ee0dd8b6a8517135c266425d988a3c8c579425198de34ca113c4771e460a9c54141f79d4a2b2a0ecc4f71549058629580f3073504d657b875115e104563a88dc90b563c8c1538aa681fb2ac44be881f15ae3a944df40f385fe3a22025c5330a6a2a8a024c2a71561001611785970e2604d4329822f026a0124025800500cb05440ff404b9f0e089a002c13507a20124002822f026a045c03180bd1e4e12fc1df837703ed01262ab8134808b2a6c1508a76802f0a8c1528a66800b00141e78134800b04d41e886b3000a14040ec8005802e04541178135000a01140248f150c8607fc0fc85270abe0d0c018839b05a60f32024c115000a011400b822f026a0b5c0ff8df103f214b429581ed03d6157c1cd822d029e00c425f825d05ae0b641a183bf077202f472b81611eba121c34140458092011459580f31f2e0a2a002c01700c604541178643000a07fc0fc86591c22157c1a180fd1e290016002804500962cac07983430dc619aa00bc063002e089c09a4017800a005c0328b2b01e63f8c3718251097e0b0435b428b965603cc2748da8822b1acc09a83d1022909f63758ae883ef0aec35b411585ca07142aa822f026a018c0fb84bd0d4607fc6f881f9027e0f247aa852b03da0a2c78a855f022a0544734827d097a0c9208ac22f1be20f240fc81ff026a0b740a7839b077e0b4c05e811508650a2e7aa813f0d4612f40e2834902aa0544116835b051639a414d827d84fa17d452d83fd12590d6e67a84bd1a9e31cc244830d0ad208f21a4c2bb06b503f61178df103fe04d41df83b901fa2be216eccf508520b72172c55506ee08bc0ff81f7097a1a74489856105c90a6e25e829a83ef08bc0fc85270a5a07dc7e4857083ef04d411781f903fe155403181f702aa05441a4855283ef0ddc25f82bb03ed0a6e1bb829a8ac30b8c01145558d6615522afc60311d115562aa81d9826a07642abc349044d15563598501845e04d47e383539fc6)) (q (ReplayFast.packedGroup 6 0x8dc03c806d014313840508fa1001e12ec7eb8487030e212c0b4c91d140e05a44f841878a3202ac0e385370c42061c1458199022214cc35b428b95c61c6456f41879372243c4d38169859233ea055c885111a224c3de887b0a661be2050c4bb0a122d745598f3f1e2101b600e8fa10dda0c9428c8533015611fc0e385670a6e178c2d7401d89ae02842918919099a19ac2ba83551d7e10b400e806d030d01e6072859f045e039411b800b1f421bb428c847f07aa085c0b481330c42114c0a181c70c9201e44d0400b801612ec1c5400b89ae0284291800b123213fc0fe423781ca08bc11b828b1f4216dc5ee862913ee27a448e8a0713e2260c4fe89d3141214d416146298a3218a40e387cb0a6f1f543e6853710391f2e0e387c70a6a1f2c0cc8acb12d21f0c57147cb9356269c4d886f9882e3a2a310c621137918a6442888d10f6105c23c45b7846e08bc072828b09be2dcc1178fa10dda146423f81fd027e1a742db8807101a1fdc40187f11cca20722dbcfa10dda071c314862117d605e42db8de71c2611a46bf88f112d23e944ae447f910a22643de887b106e20fc23f88688c431be44bd428b89be08bc14582110c0a1d243108bdd07b508de0ad82368f4f1be44de4479910a21cc3de88371d9620fa11bc0e51f4208bc23c86ed17de08dc28c40278eee1a74013477789be27ec5468165004d04ce40387f710061f5440c87cd103a04cc179853f0f4d009e28c87c70c521d740f286f91a56325c013475d926224fc4b1897b0bab0a842ea46f995aa1f0c57946299372243c4d589a1137a0574179804f00ba303228cc7e7105508de376846d046e071c08142378dda11b40e387c70a6a31bc33485670d0a369c2de85d30c161e2c39584690a32115437c804f1b32265c11b819c88db22644398837107e05e429a846c88f31d24302845d09be19ac2ba8f8f091e3d4c6d6847881cb08bc07285e10c521e6c07e875d001d03f64fb8a03109622e448e8a0713e2260c1bf853301f91d763ae889b15ea24143b98c4b15e11d761b0875d0a66082c78981111d6d1d763af857d11f51d4e3a98a03109622e43ee89dd0a66050c5f381c914151d4e19285330ace082c2c485d302221cac3de87d51c2a1f32314c5e101ca08bc1ea8217047f140411f82170ace174c3a9423f909622e448e8a0713e2260c31480fd828608fa072c22f03fa04fc3bb87e117ba17840728ad701fa342457440e58f961f940e787e701ca040e3fe87d50f9a14d47e840e58f8e14d43ae8669020603946a247e7915223fc45787c50f8623ba3f2c88d10e61ef43e0853503311f86117813f03c217843b686ed0dba03fc3efc4bd0fb70ddc16e87d881ff226444a882b107e1f0407f47d9839e34fa3ebc0b90176019a3e5c9f713d21f744f8898313fa18a429a803c8edb136422e84cd097a353c3b689f50c091dde0fe813f045e056c3e58fa10dda1b743bb83d50e3e14d433485670c8a174c234872b1d5a1e2e3c589bc8fa707243e7c15d009e30223e5c15b0de7117426c84cd1e3e1bca3e3ca99129e2aac43989a30f87030c78647bf965e2b9a310c66b0c411ee6403881d1e36200a1d8c5eb07611ede276845505650886481881d04422a223d5c88512c62b444d588ef15aa05740bc8d008f4f115407c47a5809e2a1228cc519004e14fc2a0895c815723d455c89b115962b9c40680ab14f51e860e480fe8f372ae4565837f12d22b8c4d88adf0c1f1504185c1e50d410c0e446896915c60c2c406428b829a1174302828b0606183a1b5cb9908510a2e145836b123211e47a9426595420a9c53d40cf84ca033a3c8c471001d13de57888fb08ee280c4da84f712e109c64098af111f611dc56f8a03136a25c408881cd04e11e3e4be8ac515ee2ac43ad81e506f6150c2298e528f170da440e8f4315a91e16342860b134e2a0400743c98792268a32fc533123a27c44fb8a090a860dfc32f47838a9a3b4a280c8fb0ebe14023c0c54d0dce2d94252477d9c5e33aa3bdc4410b0603c22fac5f513591dae33381350c5a09743b547798ed207f23b5c9b515d623ec3b58aee8eef2b444d588ef15aa1dae0e680fe8cf7079433d471f9346253c4f488e115620ff427b470f937e24143f98f6715ed173e501870f0b9e1c7a290c5890a411da626d84110a5607b40b084cd00a60c0447b401383d6004c31b4767842e268c4a789e907fa11b20b4c217140626d45758aa512e21c3c5778c6f0a82079458d401382d2004a3afc72114050f261e4894e8ebb199c3ae86848eab2b3c55e8759082e2b7a2e8c6690ace18d42e987548b4f206455f8ad11b2e2b8a00ac2170cd218d400a82170cd218d43af85670ba6169c2e88f2315e91746791881912ee23fc5718255039a17422d3c9710b4e1c5a3afc9b91e4626d23aec6070c3a1d743af87fd1e42200a3afc75f1dd23c8455a475f95262a646cb8aa08ebb268c79089a68df72bd456289bf15622bc44be875b06f61bea3a9c72b001e0fac3a98435054a268c4a78f4315311d563aa8015802a280a3adc81f137e1fcc4be8bdb15ad1d5639587551e46204a3acca030e4207623aac72b1e461d4e4da89711e862b3a1d2c53513462aac5498a99145a0b241d28b008e8b1394295839b056e123a2f7c5ef0cb1031e17f80c684fb09f4007473f8fba27744fe89e90dd6) (ReplayFast.packedGroup 6 0x96404e4061801214b429382cb00060064013801301423e840f5818d0a5a155403084030a62334c12c808700cd01867d082710a66155425b87ab0a3217443cd86850286187441f887b1b2e1ef2009c0190b3e00240f6855101b2009c0018fa103d6063429685270596078425b85cf01fa1eac299851900261bf437d86e5039a1e140618ca4802700247d080190a4e11040094027803200240f5852b0a4e03cc1a4830105f6188c341401980060024293802700323e840308be900da027603382170516089a036c1ed0a5a100439180d280c30184013800300d9018601380191f42000c13886d5001d00660138003001214b429382cb03da14ac34781e1096e018417282ef0032178404e8187187e0e2a04ec4b703c2149c641809d187e143c446886911361ef4114884a813b12dc0f08527190630fc3c9829d058d018601380090d1e000c2f087530f35009e00180090aa2009c7d087110dda03fc28c82c3038e050c324809c804f000c004868f0aa20f5410b85e1047d000e0028009004e011c0aa815b00c20f6c281800280c311840b0404789ca07b40f5852b0a4e14b4245848f056e0abc1f7839b1b9612f4023806117e63abc34b40278012009c070813f03ea0acc7d0813307b6137c0f685270d821aa45b9822d0572097c16acf2d0add04ce7d0813305aa01e2159c0090d1e14ac26c80e103da1334230822d060e1db2070c027001203841ed8fa10a5604cc26f848f057231e435441338a5a04cc2008cd305721e4a099cfa101fe0acc16140e18d1e1a62013c00903da154409980e11f421aa41168027080e2e62070c133174a00240fa813f03da154406c868f09b23c7c2f080e0826700240f6855101b214ac29384791f4211b435480ff0dda107c26f81d705c2123c15c8777074a04ca236c00908f21544236802688f314ac26c8631042111b62368fa10d520ae425e848c88db118415c821088670dec5384227842e280c425822713d110be7d088e10a6a02ba13ac3b11411021e38f82750a6a021a161cfa112f628243d3881c804f3e8437680ff0a32109429a81330c420b0c36e84df16e6009a161c1c7058619a2212c7c70ff9038611880e103af1f9c45c40e1846207840eb81c70206305c6518b0f01c2082a118c87310d21f0441582310f790fd625e8d4e813b26e43ea89a1013a260a1f9cadf1026044450143ed900e013c53a43e982ba0bcc0278c0c85671b7439c845509da0ec445488f50566235a1d8c1c909da13e432a86570c8e18cc4198b25121d0b0e2c282c309f205e427689b8858716f4322819d1aaa1e92004c00903f10a2e7d08275051602ba113c2c31171061e10b869d027e2e942f087070cd218d41c581871562089c578438b90e621a444a88930e0a21ea1b7c8ed0f250d56454894f127e071c11842d585aa26fc4be8ab103ca14d438742d585aa22e450389830f42282216ac1e1039e040c587808683af075c3ee418783c2073c0c38102858f30e444688690f7a212c2f2885e81ff11fc415407981fe226a00ac4791095002603c801504360022161c91d140e27c44c181e50a82114428886a48517071c0cc82c680bb0a2c47a400d91323bcc449400980ba005403c800d045e0b0c10b82d500123e8438b80af02861cf2163c9b105170a2c57340af915222bc3e288b90fa223d2004c22f00f2005402e82c703fa135c1d88f1700120fb41f485750ade378405742d585aa0bfe449887b10d2233c43942d58a760b542ac866f0cee19e431585e305fe0c9442188471c562112192cd050222105435d42ff8dfe1ed216ac88710c638ac43542c789ae3a0426685230bdd0b0e200842705aa12ec26b842506e2141a02ec079001a005402e83da854b1f7413ac7c5038e14da11bc96915c63c344d84101838e3262033cfa1109611b4415405d89be1b0200ac079001a08bc02e810100323e842aa84f7046e00543c9829d086500660808403096e08bc0f083010bc208dc00c8015140627a448e8a0713e2260c1bd860e802b085c280820b002a1dcc0a181cf0f8a066447a4019870e034c05d80190bd6019a080c4b7045e07842f082370202085c38387350bfa199c28085c30c5a181c3978e150d4a22a211bc88d1126212c3de87c11c5904063c980bb11da3964033c16515fd01761178079001a01747d0806717ba1c7c08085350bfa18f41098087046d084e7d0891d140e282c5928a08810f3e84105877302221acc2234067845e3e840f084bd010e084c200879309e6019c05f87dd0faa206478687cc842712f47d081e10e3e1cfc29a87db0ee6082a033c401070e1e4c27980b901761afc0338165042600643c34087911a212c3de87c110be0b8c043405d80f2117426c8b5f00b908de75b810283af27a445c89dd141614d40e48be6830f059c55887f30e022ba20b3c1cf02ce04440438275079a300c2ed416791ea25a457187cf14f504063f2884a80bb136422e8079097a1c74266400d87ba08bc217841b07fe0f5402e81011f4204dc1b6836f058e3cc40068d3b0576031c25d8d5f18d635941f98c8c826f02e42c3405d87aa08bc0c3805d03ae003c7d0871f1f42173c152843280bb12dc0f083d507fe106c00782bb0a2e02e417f81371a7a0fac02e81670fae1f020c3c15b01cb0ffc20d8ed3017214942c383f5069a0dca03cc22f01ca)))) (q (q (q (ReplayFast.packedGroup 6 0x14cc33f8e130eb6003c29986690b6218d405781c902861b5c4f18f1283c703fc0f08bdd0dda1b740e781d986ee0b7445140ff81fe212c5ee80aa839b07844158899107e1ef43e08885030f05e40618c9e827b0014001854d027a17bc64a413d800601b62a6877d00da12fa04ec74708c612fc3c0406d89b21d246e0831e80c321a4442889311320b14439403988a6115444740098dc200e45924003800a000c004806100da02741ed412d934e26f44da89a30a3e268204ecfa100263634286817f13aa14d404e82c3025a04cc09e890f0f9a24fc4b180c3184504f636880a0825b3e8400989d502fe14d404e82c309c605444fd8a8d02ca04b4487875d0f9904b6050813d025a206456885d514bd04b60f2853508aa2f3431f85c30c3238544fb812d0fb904f64dc89a71356265c0ae82f305420b2468d87a31a4102864d087f7150a27743e18a74813b3e8444c8895106e20fc3de884b110a11540f280c30fc501b60048fa100260184001806d013a04f410b80190bfa18f432a8213014225dc4bd897d039e0de2050cfa10116028209ecfa1013a139c0a8815301ca253c4b487cd12fa247449f8535045103967d080a101be14d44f487fd15622a841e681cf17a1037e2fe867f0bb618f47098b8f042503665048aaf15122b9c57b87bf0d4d02864d1853501bd02760098899112a20dc41f887b10e611540f2837b0a6a3662036c0610012000c6c6806d0aa203940fc406d9f42004c0bf89d50a6a01b416181cd08aa02744ae890f0f9a25f449f84c512c5027604e81e502ba1154320863f09da17343ad409d813a26e2036cfa11132225441b86d3107d0186001822500060184626840109c63c7c7d080130012086404180d9058604cc299806d08a6078c09e80a112ba2db44b1413d9372243c4d389ab06fe1b3a099c1871369036641f80d9112501860048fa100060f54112806081272bbc5788adf15d625c43db8a7e80c308640098093003204cc4bb897b12fa247427680608267006429980df011714cc2fe86670b86176c31e862d0426022c12e40df937226f404ec9bf0c122c9200cc0191369024e10c888d0d8e003441f889301b20a74200803a80c3073c175403d82ba08142238a0680332bbc5788aeb12e21d7c24c40098006137400c80091db600f4626813d00c2024c1298005042e178406f809d12e2043e4a789770e8224fa04ec013042e0794087801303ca04cc0ec820914f61fdc54289dd02ba0272104c2a7189e2ccc1bd8abe83b32a843fe8b9513d104ce44a887b10e6175c434410f91262bac1f987571405037e3ea89b51362268c4d089831842176c3138324812715c42ba85231295018604980f31e0d00f601e85e10026000c004801901a6085c0308971129e25744bb837b08a20a6c3a78d9880c3137476d8e5d00c1009e449802715d501860f282170716018406f86690cce18d4303872f08a21a847d8843281bf2b7c4098af114fe043c75d406183ca085c5558aa115260f34552845102ba17f42248d990b860eac106403d8006002400c85e101a6397439a40098032000c030813301a63e84004821701be2754009803d10320c2c3e6403d83b2170c31e820912ba258c01e89688413004c0f28209041e08443508abe8423004c0f2803d0411083e0f2888d15c62ae40ae8451093608341d6861484131a8456841d98026185c2d38451179a25744b18d9712d100263aa8009045e094c14881f881bf1f544d589a7136a26c44d1841704a21b1406f81628267018400c8003189a104c21b84bb02a21d24194821081a7054434c4061800a17840308ed9003204cc069817f030e004c4ea82170df607644bb879f127d07660f2818d054e3f7c22881cd940e396c395418d93ba1e24434417f884a27a2099c5e10032018410b8ed9137226d44d187411341034e030800309ba034c2b540f38a56149c32c817f1231034e25d83a080c3000c22e832302fe001478385270cb10066001822500061374360806103c6000c10c84dd1e3e0064009808301e6061c29980a112ba258c4bb87cd06fe365c2288de28143036400980a10266004c06940d9802620dc06c8884830f2b3c449881315d625c43e18a0281e7004c4dc89ab134e26d41bf86a08107020c4d840618006137436080030432137478f801900c20894036c53300da020c079895d12c61f3401ec37f007903ce041801303ca028406c80f302671f74401881906fe148470a40f38026020c05080d38a66030c0708a0701a627c2070c1110b910366299889510f61ef4069c451041d02860f28ad1100e27dc442815d04aa02760888bd4810727f4565888d101a030c11b406d937211440fe813f053501865678893136a204c5758971018637cc013cf0d1405006600c853b17510066001821909ba3c7c112853b0032009c036806103ca260439b879480db245c036896480c301842ac866d0b8208240ae89ff0f32203a030c9f915b2168c4d640278a76009c030891700db1f244af808312a901862ac866d0b82018403689ed04aa2692036c6770c5619bc30b84171c4e16d412a86aa80c32b344d48e1513e5009e2fa89f8803321fc3da883b10ee0a0c4434003800a000a009c01312ba14fc4bb40138a82150c55f400995be2af4567841703b1000e00180090a5a00640138fa100260184201853119a6) (ReplayFast.packedGroup 6 0xb7432184fd1e26195432e85350b96178c2ab40a1839e026e0f081d881330064001841d078e094c0a0808b9b4e14d438f40639f42018c006815302f5018e01b8fa10f7a1b1c00c845b000621a4031817b111a0544142885f0c861bac43940638032000c1e3814100cd00de00c845b0006153c71786050e9212ac01b80630382077c04583b71f09022e0a88285065a0e8a031c2d7165a118c2a78af907822d5427781550e8900de16b8ec48033000c7d080190fe62bd44be89bf1136282c0ae854103ca194c3b98bd480333e8401b800300c6054c00c8a031306281c48e884b0a6611442a081e51b32022c5cf83cb13ee0df44f4401980063e8401b80630ca6054c274809901fe026c00c853301c619a41f0875109da04fc06f89768137225444c889309da14cc1f086688133000c01b80630ca63e845cf80d3010604cc299856701fe174c06081cf0796066408140639f4200dc0018099123a212c04d84e702a2018c050865301c9026e7d0809913ba281c5018d2513a502667d08037000602640e7809b09ce05440318653014203944a7893f12d214d47be40a182a212f4248409b839e026c4bb893f12e214cc789874106be253c1e389688137073c329809b047a09f204dc083026602841af8e2281333e8401b8003112a20dc41f87bd10d209540f2809909ce054403186531132223422a84ed098e04440bb81b1038a36d4583868a81331ef441f8895112614cc33f87411c2621cc11e814480c7034c01bc003006e194c7d08063120a25f44df889b14161dcc57b81c70d69018e00180370ca63e840bd8063140e09d445c4063800600dc3298fa102f60f2c0434037801a3e8401b87f315ea25f44df889b14161dcc3ba40379f420034001817b006e0c4c5cf808303ae07240318983140e24743ee89f703ca150409e89e90a6a0df477486671e26366404d80990c0e0d8422b814680c700347d0817b000600dc5cf81d7039204f40c38102806f3e84006817b03c200dc50389fd117224744ee815d03920d7c7898533161212045014037801a3e840bd81cf0006018c08181e10a9e061c1c682cb02ce2e947dd8591006d061e041817f022214d41054063801a3e84001823d00c61d4c041417b83c2223441b883f0f7a1f04425825502221a2c5828883162104f61e5800280c71174230864307e900361e780038006003403187470dce313408580d7000a099a06bc4e303aa07042d481b30672142a031c0d700c60f6a092c88d12d227f455085350f11018e00682251f42003410c800300ae018c06b854d01fe04f42998125103e2ba450587f317290496001854d001a3e8406b806300ae086407f813d0a6604943328ef2827b31e41c3821915be204c4b88a0301c2109c31b81f1169a02fc1f280b50a2903fe41f87d5136226fc4da8983022215e2031c0d700c60f6a060c837028a1ef2031cfa10006003402b80d70182089410c80630a66159c33f85d31bce1d6c71480fe824b038c50440ff8a6604f407f80e3024a201c4068803082e1ee2092c1250186362474b8278824b22143c4896281c722643c4897a80c72b7c4098971159e018c06180e1140503067d08003001a015c10c8191107e1f544d389bd135626d41bf80c11c52268206bc0030f06000c00680e31b1a035c7d08141042e04940bd80050f1e04f41ad86670ace114c31685d307923ec407f417b800600340718d8d01ae050410b8fa1000a1ca20a0c54d19fe139c0a88c130cb60af40c78827036904964ea89bd134626ac4d085350da226d427381511e16162a06bc003024a035a09ec187123904961c387310cc1035e7d0800d1b1a000c071821916820c342a680d7027a14cc0c88141024a2b5c4be881f158a2bdc54580c306fe07942a1845302f505067d0800d1b1a000c2a680d701c62d041868219032204f40a08124830f0794299818d0fba27c450489f70a86114c061837f02f505062998003001a038c6c6818712ba0da43e68963028224fa0c3c003001a038c10c8d8d000a0794299818d030e150c43d878913e1061e29985670ba6199c316816b0f16114c381800e82d714cc50489f708a636641bf89f0828b212c7a18884824b20fc3ea89a7137a26ac4d0837f01830bcc299867f0ea23bcc671863b028a0a7c0608124827b2bbc4da8813159e29fc06182f3097e32ca057c0af09022cea071cd8d0a9a118c26e87471d523b6c37382970e85015e2a6802f88c6137426781bf05a10036002800d0006153401786e70bde2de464a84671f421d9c10b8fa10f221c5a017c00d00ae3e84017806701c6021c50540e380ce10bc38f8087039214d43ee891d130627c4504856703ca05e41bd85bf0ba6090c0ce80e31a6500be017800281ff063449f40af995612fa02bc00d0006153476981e1005e3e842a686b901ae0734057871f0a6a1b9c1298057088e22e202bc1c91e92015a057c905137e207c57b8a0b15ae05e406181c7193d015e3ee89831412061c4fb402f8a9a118c717809d195612aa006c005027a3e8407f80030dce2de42338747021616b42a68b6504ce01c40de83d5085a220c1c38c83084e003c3c98b4d053a00bc02b800d02d60fcc29980af007e064a07fc063027a000c2a680ff070e31e43c981e31906109c2988b4d05f1078e63c845b05720f9207fc3d5027a3e8407f81e304e2)) (q (ReplayFast.packedGroup 6 0x34e00180a108221b240a9800d08b6034c3bc8e2f01ae33aa06dc10311350286001800d0a9a030c22d8fa10142036c50589f7109627744fe89e90a6a049427389d3021e17fc504412593ba0d7c6f488b881b73e84001800d0a9a116c05080c301b6139c0a8810f151a04940998af715162b5c5748ab10bfe2992099c37705ba073c27e85850cd214d458e8a9914da0bcc5574125906e20fc43985350aa5043e2a68e2f1d5236bc25540db9f42000c006854d0186036c44d87f31562241429a8c7e81b73e84001800d0a9a116c05080c30206073c06d4029935600a44de40db824a14d478980850415030e1b282b1043a07d41c140a1881613ec609877b000e07b4312400d9f42000c00680a10186281c4fb8983123a280c0f2854101b627a41be86a08187030c0878217137e25f444d8ad715ea2ac45788e150a820df4228867a821f030c10b84110d9203fc02a8f270ac603d40868007003602fc17c813f021e073c01382d313723f444bb4027936a009c4b8410f906e172441f40ff842e040c10581cf1f7103f625b800309f6046432982ed001e0cfc19d8e470e2a3cb418e40c3896e104436486370cfa030c0fe85cf027e14cc3b540a18006003420886c91f42054c5ee80a11416281c48e884b117227a40ae81c9076214d450486690ef216c40b940a197ba054c0f0813d020603fc0e780a10a6a253c38f848114e502860e7820b0cfe19a408685c10b0a0bb427c804d09da04e40bb8605013500367d080030142003450389f7130624744ee8a0308a215040f2853301b627a41be8fac81b7280c299891d13060794503854108a227dc39383cb081e27c407e837f00760a747ef400d81423e8400180db026600340878a8b15622bc41538144821f073c10b80151b4e1c84087825513421d044dc400d842e00344494133826612dc1e58f95081e00ec14e8141028b2bd421a8af0828305040e78147028a1e6a0a3c533162e25c457586a302ba2c2a0a2cda71e261c841af8b331509050644a8435112504ce0f084b7027a1f6c071c837107e224c2ae882a81b702847d08003081604641ea870901ee03c40718051035e0be40fe801b0a4e036a071c2170232102c07b84b703c23eec15d80c71a7a2ed428087c102e21b7a050cfa10282078407180a11416281c4fe891d1096277445c815d06be07241d88f131412120458440a181c6000c0a08fa1014204ca0a0c4e71e0e0544295873a826704f408180ff0266049429a867f066a1704276809b813626f207fc9b912ee2aac07f88fe827b26fc4be889b0fe62bd44828ddf1bf2385a099c4d908ba049429a820b0cfe04346f38e130e92133c1778177027223c4026837d1cfe0f9a092c9a3129e23841e682550af9040e41b883f10e620ac07fc25501cb14d47a440a19f42000c1b282b1081e0864050813f19ee078403c80bf0fbe0382071cfa10006102c27d811907aa194c60984d901ee03c44ea81e10e3e00643008fbb017e12f407080df0abd03864df897d1e1a2bd206fc535039e2edc78982e91739035e1ae80ae81a7104436481ed0ac61da2061c4110d92136c31b867d001e07f42f588f71c1e014c6fd87251d120c9c196834081430d9410c876c813725ec70a8af2810725c470a8aea80cf282442583b3117100de7a78e9a802b268c7e8894e80231964008856e801b2254434874110e5000e001854f001a0d4c2fd800d000602847d080670e8e1b9c19984150856099c1e58759002a003c01b84710ecd00de06b8dba802b0034033833301423e843a3841500060f3c37383cb0eb2005410b8253082631343b380d30106026c01b891d1152050c1aa40379d4a00da041c96903ee26c2033c0a11f42000c06183cb02fe0f3c2a7806702a61e4409940679f4205fc29a808300ce0b0c0eb80d301be038448e8111038e10fa070c53501c1037e29a854b1305030e0068003079e02847d080830a9e04f40bf8413189a019c16180d303ae14d406180df01c3079462140df927e1bac49840d39f420a92061c9a1135617fc4cb40a1801a000c2a786591d4202840e08c948183135c28540a1801a000c2a786591d4206f40e086050976142204dc9830faa2e544d840999802385201bcb9513ed0036002800c8033225441b883f113221cc442811d1056150422a853506fa03e2006c019001a3e84505400d8032000c7d087f312fa26fc40f800d15d22e540708535017e030c5588ecd15ad00660018fa1006e006450183cb0f2227a200cc0191f4200dc001800d01fe0f2c10b85670ba602640e7812506ce3c4a04cc8370182074474b40198006006401b80871f4202645048a0313ba3bcc15189d2813300dc7d080030032021c32980ff0132085c33380e30c5a026c3c4893f12e235344a7409b8f7a21a4114888c8133000c00c8fa1006e194c043854f0132108c12384011cfa0e1204cc0990a660fcc35b409981fe02640e785fd0caa0b7427e4099906e1ef4449888d04aa3b9a043c4631c5e1eb201bcfa1000600dc425808716c2274c4f48535079e27f41b08f1302a6018a043cfa1006e003439f800d1f4200dc393801908b6000c32187b11096026c031c1c9117100de7d080370006018c0e7809901422d840a980868143000c20e83c704a63634045409980c6073c7d080370032116c00180990142139c0a882850dc6) (ReplayFast.packedGroup 6 0x1cb42444015801a1f744ee8a07123a22e40278592801b0034482897d15ea071c0ae8d06801b073c6438d07162e364401e88a88017105c0b1400994122474004800793ba282417989f68007001c7f280030016003434a867d07b500360018007001a153400a802701a6320c1ed40278006001c674800b080a056c34483da802b000c005800719d207f4340863707b5003600580071cba002c0038003001a045c1178f030afe00da006c003000e33a4006800b1cde3e84013813f0d3a01e401480fd008e18dc0fc801511c5011e7d085cf0a661dac11340159f42005425b81e107b60a5400783870f2e05a419b813d00ba0d843ec40298006001c674800b080a00a4146824503da032c18280b107c500a6001800b1cde12f2013cfa10006001c674800b1cde07f431b8047044e03fc09e400d80161b34003400b800e3f94005800d07b6000c003840502321a0461781af03f900360018007080a00340058c4d19d20f541c38219007612fc7948e590052007c1f7828911aa0fec20a80bf1f4215dc25f800f06ee05940138533009205a4070823705ba0f4c693804d927e0574542404985c60e9c6b5402980a2095a005c029000613c400588e280530f6c001800702321a046178fb703f900760f5859c80332a8456f8ae71572099408d40078006001c6f981171e0600340f58f4f1e4e1a1c0ab4015907e22bc4df89b9076226f2009c35d03f900461698a848017016c7b6800a801b37cc08b822f1e0607b4140827f0b1e00c40d4400b80621ab2003c003000e39bc00a800b09c604a470d80111f4200343a386e704b6042c3bf8267037a2a5a006c217001a281c4fb8983123a277450189e908a20df42a081e51f59003610b800d0026007400c8a85013224fa00cc0190e8225dc5798553027e1bc200cc94f01322aaa009c12d1342268c4d589b5137a153c1e14011800e002c0018e1b002a39bc06d80f303fa04fc7d08011002627dc4ee8a030e9a27a2009c01313aa085c006801900520124542893f08a219ec70a40498026275402482a71b9101264a7830b155500a610b801d9802020a00cc9a1134626ac3a689b48023153c0088ea0801b085c44a8837107e21cc442889308a215040f2837d1b31002e00a8003000e39bc0058fa1001a15343a386e701a61054129825b0796085c38b801913ee260c4ee89e9117228241be82f3043d006610b85fd0cfe176c709851b08d201346ef88ef1e7a240a006c003000e39bc0058fa1002a006450389f71306277450188b914120bcc00640198032007429989b512e211dc08088fa803b1c5c2fe86670cd219fc2e1862d0c8a384c04d84690d2200a4695801c805326e435288ae8033225441f88931056047444c800d8a662dea005c0150006001c7378495001a1a3c0054015800e137c00a8f0702a2149c079845f0362075432c40158006001c7d3840f09be13ec1998e6f001a3e8400a8a0713ee260c48e89dd13d222e4504845506fa0bcc2a0853501f1005600384df000639bc27d800d16e60ccc7d08fa7081e006406e80290bde01242fe867f0b86384c04d851b08d2005400e8d2b02f225dc63d89628053001c26f80031cde13ec0068b7306663e847d3840f0032037429381fd027e2a7c01480498a6a2a645368aaf07fa0bcc58640298bfa19a433f85c30b7a384c28d84690136005404f801d91fe385445440158cfe379c33386070051003629e801c800f000c006854d0142005420886c90092015433e856301ea001c00d81ed012a0be42978463188217ca024c015000600342a680a11f42012410b809d0e2e17f433f85db1c26013402b805311720ecc5044057937e25f40f2870e80a7073c0298057076622a412a808a80af09b44bd4053915e0ecc4de404d906e20fc425882b1a562262024c4110d9218dc25f81fd0bd623dc0298e3d0446129200ac003001a153405080d31f42013402b808701b6005450589f713ba280c4fe89e914120d7c17982a706321bdc6a64015802a2bc402486ca802b073c10b80dd00da085c342860b0cfe379c00a80e300522682071c217002a369c39082550969036e23184dd021d021e10b889b10d221cc4468893054e0bfc1c080870239015e0268fa1000600342a680a101a60f2c7ca840f00ae00ec14e806701c6036c4c1891d1406079432f40e3937e25f456b8af115ee2b140f2853308a6218206dc06d0a662b7c5678a7f157a39dc577406d839e01b43af8da680db3bcc7898a8906be2b9a033c89b10d22234442887b1cee2262026cfa10142013410b809d0e2e019c7d080a10006003402682170cd2191404e867f1c2611a4348851b0d0a182c6f385fd0bb60374036802903ca09542ec870e813b028404e800c81af12fc675406d906e20fc17f882b1a56021c44c404d9f42003405083cb009a260c48e8a0313e20794036854302d50136001840f07963e8400680a101ae01b427b85330cd219fc10585bd0c8a384c086846901ee03c4348804d017e1b6c74b88ae81af038c44d40d38816046461780f10b0607b40fe81af0bd50286006854d1f42000c06180a102b6054c0698a0b109627f44f489d3117214d41b08de881a7000c7d0800d0a9a030c050815b02a6104406d80d308b61c7c29a867f0416384c08680f107b6035c37a80030a9a030c0e78c1d0115035e215815f05e1))) (q (q (ReplayFast.packedGroup 6 0x13d2004c00303d2001c0fe8009002204a421485eb081604641ea8c2f09ea0e5c4f58dfb02ae370c095856d049500460018007001200440938fa1157a2b3c1bf8003024e3e84501889315e213ec712811907aa30bc5528e47001e12fc06f40118006001c20581e903fa00440d7840b023203da008c00303d2001c0fe81191f6e30ba004c0070d0e0022005c82b10e6226c072884a8013000c005800703d207f40a88b2b003a3bc400483da8017000c00381e903fa3bc40a8811900b630ba004c40f06d60fda003c007007e00240018f050b3604fc00381e9002213a43258fa11b16009c12780bf1c52002c12780bf005a085c12582531bb2006c6d3402789d2362c782864b027e2cac0d380271bb2010c50487511405010e6ec80ab0036085c2a6857104a6369a013c4e9081a00ec1a384bf095100462a680031e0a166c0088037025e009c26d839e8073226401c829b112500260038009007f32e42cf83da8037073c09a4009800e00242748d8b00360f6a016c02d1095006e0038e290013000c78280070012006c01b812f004e3b641ed402d90e61ef4442887b0c362232005c9f113ee27a400589fc8037001c0ad83db0013000c782859b1be2001c5ee840d071200dc25b800f05be04bc6fd84ff004e0ad40168ed909b60d2c0ee84a3017203ec1778239011a178402e8302800f000c003804d1f4215340f48b2b1e0a3c1c09f8149029e006c27186e70e8e187c3178009001e10b4027844506ae0d44328804308ea129c62e81c507e6113c23986390b6600fc0ba401b8006001c0268dd91f4207a47838f05027e015400d80510a9a07a45958b410c5e187c039401b9e0a053c0a481e91e0e37c4595842107aa006c02b80bb001e0ddc269831c80af07a4783854d0ca10156001804d03d23c1c25f405181b21d4410b8a0314fe2bc4409822915bd0136003854d00063c1402683330dce1d1c30f8037020a373a026c0030b36004401b812f01ae009e0f4805119750046001859b0a9a07a422d814d0a5e00440578cea802332ec2b08d868013138c2b683de800f000c00381e9165637c47828f070012138c0088fa1009a009c02a80bb001e121c18e8f5b089a08ec0d18351018a193c56a8ac3082e2b9a02acf0503d23c1c00881e916563ca4226823b194e15ea013c027000501360018007001200447d084e303d23c1c78283d5009a003c15d8487018e357c02a8d611c1e132202ac76f05922b4466b8af2809b000c003802783d23c1c25d401183061bbc0ac40098022000c0f480071e0e12dc782869d077a009c7d0804d00aa00240638d1f00ae0b8416f806f0036016406a870c80af003c0638217027e2e5c6af870d0d7a023c08a8447191a08144b840559132018444d84ed112901360f48f070575004600181e9000e3c1c782813f07aa009c7d0804d001e013c04982a30021014e3ed87730ee1013e055884a809b3e840338dc90125009e78283bd03d23c1c0c184dd0942098c0ef85a8800f009c0018f050d3a2e9402b8fa100a615a402a8b73009a104c03487dd13ba281c48e88b9000e013c0ae8c0c809b0f5402640558006009c78280531f42015c5d2869d00e20154209821500d209243ee89dd140e247445c89f113ee27f4027815d082e065c60784451b79014e0f48fa71e2e00dc6e8812f00a3158411c404d9f42015c0018f05174a1a7409f802703d201445598b5d00e23744186823901aa05346e983af05c2383c12582630642014c0e2804d143a24c44668a5f148e0fa4531404d8406020c026804f00f1020e47f815d115101e60d086d90b7605743038aab03de2afa038c00300a23c140e9805480a71fc43e68083103101460f4805100a6092c62b803704c60c8405340539e0a07a46e8812f1b9e158411c80531f4d01460288f1680d33e8402b80031e0a04fc0f483d500d2071403c824f049600dc05f82530c0a01b46d380710bb6144c40387f71f522072041c15d040501c60368da70bb6144c2dc861700e2068402783ed14e2389c53d4079800601a458f8f0480d3000c01383d51f42015c78281e900d2093c1258c57006e02fc06a8253014e006c3028a6f027e01b42ed85b90c2e17f42898071038e2c64589819b09860882038c90311de362446b406d9bbe09bc3e2811111e901a6001802707aa3e847828ba503d204bc0348dd10312158411c807109be2a5a034c00307aa3c1434e84d7042a1424285825304920d6408f84bb06061d241778439022201764018cdf100d015e0018f05174a04fc0f48fa110561ef44428869109621ec44a804f00ae22341ea887300ba093c62b80d50036374c16f885f05420b24614405d90e620ac434887b027e05dc0cf85bb0c0e07bc42f405786fe044420b80e7017e093c126817704a6067c218826e80ab181401b4053887615d2028c4d70a12142c1b6843d024618442ba40478fba27745038a0b123a1f4c45c402783c2000c0f48f05027e1a745d284bd008e053401385611ba23e8404780d500360c3c0288009002b278400a81770496094c58b8da680133e845038009141501460f0811d10561ef443487c11831011e25e80031e0a2e9434e813f03c207a42f585e1005200dc0bb80151e62041c126403783d2093c62b82388053078441587bd10d21f040278c1a804f009c37984d900d1009e25e84d908ba) (ReplayFast.packedGroup 6 0x302a029c44b00a301dc65f404f8102013605b8b808093021468840419702010403a891318be384460540478966307a022c3771cc23452021c32f0ad500fe155846f001d00f62a28baf1cf215c2017c0030a8a13745d78fd519e615c46328260803b15142b7857104663f2c60f84b908c600bc22c801d1c762d9c6f8813b1bc100ee1eb884e807300e400140158a8e005201cc0391bee265201cc03d000a274401d8eff125e095442e87ef001e044401f826f119617740a884e70b8a3bdc01c403f800a274442e81c71d0e00dc52e403d8016293a01dc00513a2151400780c3145614d442e85670b123bfc119892f002a00e670a8a5c806f0d140074031940220440888adc805b23ac0014029806206bc0ab4027804e073c0e488b2804f237c0e389e6804b06f40ef401f8356078200ecf9b1b82116200dcded16ca2eba00cce9110ba21042ef8820802f070c6f64015895e1592009c14306c50046097818e801b0f5c001400b87b2000a004c0170089001e5548a91059228aa001c71300062cac0f480070a9e00240fc81fd0016092c131800d077a05241fc838f1d26153c05a81db078900360018b2b03d2001c00481f9079e009400e80a3001607f41e580b90176003c620800d0a520ed41db89190e8e12dc18e84ad06ed0036051824f01921d2c2a7852f0e4a3d3c27a85690efe0c24268400b800e002400181e903f207f41e5854f165604bc00583bd1e0e069c1fc8fa104e61d8414788dd0176031c25d83f080170024001800703d207e41e781fd1656002c012801d1bf6153c1da80b901de09242b9400b83d207e42a7852f0ca6009422e8dfb017208d2004c0070006002400583bd1e0a0524211838d0a9e07a45958df103e6007c74980b50789002e00181e9000e153c004800b18ae093c6c3852f089e3c1409f806b04963c1c129800d1f420f2c10b829b0059002e001800902fa060c00680070a9e07a45958f051e0e053c0d3800b0bce1dfc6268b3500220a3c1e582c080230f2c20984650685002e00480031e0a053c0f48f07030206fc0038b2b001609cc18b801f0a5202a404b84bf04920e74758400b800607a40048f0703063e8478281a3034e053c09f8df1030206fc0038b2b0722007c01c8f8d089e12dc14d87d71025002600181e9000e153c004838d0a5e004412780d1063600547d0824b04a6003478283cb027e010c595858108d50026001831b03d20044125826304a6315c127800d000e153c5958037011e361c6f88f050b02004c3b2819508f611f405d851d07963e8400581e101721dc43b98009162e321c6838da7007a247200ac0030022001c7f281e91656007401b40118006001c2a7861f00223b0c78240118006001c0088b2b0a9e06fc0f484d70a3a15bc00e84bb08c6006c1e08b388023000c0088019037e001c00181e91656007400a84630f59007622e8012802b000c7828185002a004412482530636001c2a78df103d22cac1da83bb017202ec1dc84bd0a5e025c22e8497001e37ec04684a30a72135200ccdcf1e090056346800680233a84003400d879e001e001831b000607a45958007001a07f406684051b36093c0988945072a0e4c32687a9099612b414c400d801a00541ed400d801a38a40018df1001a001c2008c4d002a000c5958011029e05241c9859b1f42009c0f4803b001e12fc1bb8f290926125c16687a3017202ec0248e3502d215b43068052802b000c6f88027002a3e84003800d1cba004409f83ff0836000c0f48edb0292053c59582d9072614340e584b707aa00740d581af0b361f5c1f5800e801b00547d08027000e000c00c803f002204fc014800d04a6010e10b802d009a010a006c0030032001c20185a5002a009c01f80111f42033c2f580ad0b3604fc10b8ec902ee011c37381e11f4212dc0068554808f20ac3e08d908053033c595841b0aea098c1548028807f00640138003000e07a47828269070e320c27f824b0ada1b0471a832b040d00b60278ade8033000c0138011000e00547d08047007e07a409f801d042e00b4125801904a60134027c813172a280a026c7510dfe28242ed806c805b085c09f8177005a105400c804d0ea21bfc40e86751411013640988fb055a29fa01fc0cf03d2106c76d84eb005a092c1318321005304dc6f8401d913221a4449887310f63ef413d4015804e001c00181e9002a3be426e80d11e0a053c01f4015800e1b3402383db004e007426b81e10006001c06780110bd602b45d2859b027e07a420d8747096e013400a8028809b001c20d8747008e14ec01382170ab5011e003802706de004200ec0071db6007201fc0031fb209aa013c007000607a4595801102a205540138dd101a208b401f840309ca0bf415781b8808721cc3de884b0e02223201fc01102a2009c003800303d2374459580d1045a00fc1ed8401173100fe0138fa1002205440aa805f00062cac00381e91ba23cc40a686130b3604fc76d848309be0f5411881e1002b0054023402d9b9e15d2013c003002205540a68007165616ac26c801d8d820f6a008cf05000500264f08062800f001c00181e903fa004400483db1be2103c33840118006002400380111d0a0092008c009000607a400381fd00220f6a00dc46319d6127459c40119be2103c0088e4d0036016c07b401b81d6238a008c40f0172)) (q (ReplayFast.packedGroup 6 0x43401d4001800608cc00387130056000401d8010800300340018233183e004c25c80070e2600740078df503d614ac002801b005607fc00083d10a8a0f5c2b78db71c7636f43ce8405003e00a43d78b39085219cc074802306c200241714013801e000c0038233005607fc1e88c1f001a151400a8687090a0b5438d400f800e000c11981ff000a307c006800f0d0e0544241837703c200642b58023198e03b403d8c1680232ebc0014007800608cc0028713002200040018233000a00346f68baf004a36dc3fc8ce480031c4c0068021000608cc002801b0002004c00a8007114e00fc47e4007801a000c119854507ae0f44002802100020784009801505aa001c29a801b007200bc48d8017004d00be1198021007e08cc0028df70042005450281c71fa226da013c1c71a69005e4ba82c912b5001e00380271a69004e00080030466003401c8021000a0f441eb804b002e0074017801311be2a8c1d98aac805f2aec56083b311c9004e010837b005e071c018801315d900c61bd873312de3f446f889b2805f23e43998900803b003400183d10039005e4f389ef116e004c5004001800608cc03280030466001401a8001002336cc00b4001800637dc01a80030466003460f84b90002000c002802f0a8a13a40188e47006606cc00881b68063000c11983d10a8a07e405e803b0a5a14ac0204001801a000c1198005003600e401083d706ee0aec01b81bb006237b45358025000100ee0fc80bd03da042201bce0f005900d6001823307a215146fa8da30a5a14ac0f6802b006a02f40848040806b00ac00182330a8a0f5c15d800d183e0ddc6fa852b03fe12e4002801b007200841e8810d022615bc20a8e3b085a1e7400f803500130024000403580961ba2015c0031bea07b46fb80b71c8e00aa00cc019007207247c8401b8006006c2cd8dcc8057000c2a2802a8067003400180251bd900ae07b80ef0ade1014188400d800608cc2cb800c802f37c401e4001800205b2006c003183e12cc5d98545006e00ac00b800c80570f5c023400d8006151460f84b3006e00ac0028043001a00cc1ac80c10006307c2598037053a00ec01a878d10da3bcc437403780660d6400180370482000c5d98545008900ee0018bb30a8a00ec022c3d105a900ee1cc8003183e12cc2a28005007600ac0238043008900d60198359000615140028c1f096600ac023804301820aec01a8e6b189a117c19e404783ce39ac5ef404580060e6460f84b300760aec270803306b2142a021cded037a00f201dc00300660d6412080368067000c0118ded07a22ebc08582010436380a000c00102de2e82015c1e91b9a180c147803280433e8444d80211bee20f2010cfa1113608cc005888b000a212401587bb022200e40ff8df5027e0f5c43885350076008418a88908043008441a81e5000a212412a86c302a2055441481611ece225a015cfa111360f5c015403b8072002c17181ad111500ae0028849004220d47d0889b046637c441e8039001621c429a803b008604340154043882203c41768dd707a23cc201dc2e3029500ae12a866280433e8477f889a8033003c001823303fe000c00c8005108200ec357815502a2208401084090056120c25984af0072010c27d88551efa171c426822b1d2100ee00c80030a6a003c4278233056100660028021001621543d98841001e006400186af006e00e401d853504522134272869303f500de023800e80572d8c0014019800a210409f87b3001e0544410802b007200dc3b180190bb616e430281771af100de00288410222002c42a4019800600dc00c402b801e000c2a2802a808700e43858840808315cc048852e807f05740004033857e3102015c4b304ed008611980028003015c5c08001008632fc0158d0b00420ba468a8d11069e112c02f8374804300cc6288057170200840008043197e014c24f858d010201d4688807f18160d3c22584191a060cec1ba8e8f0a0a0102019c04f1a22000401982db05260b840158043197e3454225841906ea081c024403380ae2e04000834f00b900ae02b8b8100ba0004028833700660132000c043197e02cc02b8c811a1a00ac6878c5100b6000402c818a8003016c01f8c51170200840228c81011200ac6878d0d050e0b9c68a80551a261ac40008599024217dc17b84c10a9201fc03a8d03181606941d74055808632fc02a8ced1b71016e01f8b81190234341d68d1300b601760408d1080b70174031403f98a22e040108045190202240158d0f1a1a0a1c0218cbf1a161a6c030805b1a260ea40408d111b7e0f7417a85f90bd200fa031c04300aa32fa022cc51190202246868043197e0c4c0278d11008a342c02b869b00c20154689405b9cda01662f6849f0149015e0218056808b0114028c051181501562218938808b013c6888313008632fc7ed80ed08960112027c043009e32fa026c34f009a398c27d8058809b0cec167805a809312c41ed404380ee01f434f8c0a8057013465f805500560cc4021402b809a32fc024804d005632fa026c04d1816018c1a683270b29018e0278d10809b01d402640618d620eb42d085f11cd9017e282807f1a05017619b80751815015e05b8cbe80a731441d483bf014a3202028c075170202dc028402b869a01f45c0837306e2014c605802b00b604a4753405580ee) (ReplayFast.packedGroup 0 0x2c0168e0f0e26000c11980110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28737 : (runProg 6 (evenMask 217) (s28737,get4 s28737 0) p28737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h52 h54 h61 h64 h74 h76 h84 h90 h94 h100 h108 h119 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28737 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5025,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1341,Z5640,Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6937,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3677⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5167 u84 84),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5743,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2598,(R Z7217 u28 28),Z2598,Z2598⟩,Z3874⟩,⟨⟨(R u71 Z742 71),Z5307,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1905,Z6265,Z1905,Z1905⟩,⟨Z2917,(R Z7576 u52 52),Z2917,Z2917⟩,Z4358⟩,⟨⟨Z1054,Z5515,Z1054,Z1054⟩,⟨(R u57 Z2100 57),(R Z6808 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3326,Z4638⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5061 u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1392,(R Z5664 u100 100),Z1392,Z1392⟩,⟨(R u127 Z2437 127),(R Z6994 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3756⟩,⟨⟨Z493,Z5215,Z493,Z493⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨Z2649,(R Z7333 u28 28),Z2649,Z2649⟩,Z4096⟩,⟨⟨Z811,(R Z5444 u100 100),Z811,Z811⟩,⟨Z1951,Z6714,Z1951,Z1951⟩,⟨(R (R u57 Z2948 57) u61 61),Z7612,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4438⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5540,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6840 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3430,Z4700⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5115 u84 84) u100 100),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5682 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),(R Z7070 u74 74),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3789⟩,⟨⟨Z606,(R Z5250 u100 100),Z606,Z606⟩,⟨(R Z1762 u100 100),Z5811,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2719,Z7416,Z2719,Z2719⟩,(R Z4178 u84 84)⟩,⟨⟨Z871,Z5464,Z871,Z871⟩,⟨Z1971,(R (R Z6738 u28 28) u74 74),Z1971,Z1971⟩,⟨(R u57 Z3033 57),(R Z7736 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4498 u100 100)⟩,⟨⟨(R u71 Z1169 71),(R Z5587 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,Z6875,Z2226,Z2226⟩,Z3572,Z4932⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5138 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u127 Z1592 127),(R Z5702 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2542 121),(R (R Z7129 u28 28) u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨Z654,Z5275,Z654,Z654⟩,⟨(R Z1816 u100 100),Z5843,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2812 126),Z7469,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4316⟩,⟨⟨(R Z964 u84 84),Z5484,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2047,Z6766,Z2047,Z2047⟩,⟨(R u108 Z3105 108),(R Z7806 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4564⟩,⟨⟨(R (R Z1234 u72 72) u84 84),Z5609,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6895 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3618,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5037,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1363 u28 28),Z5648,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),Z6960,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712⟩,⟨⟨(R u1 Z389 1),(R Z5174 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),Z5748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u122 122),(R Z7252 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3878⟩,⟨⟨(R u71 Z749 71),Z5422,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,Z6405,Z1919,Z1919⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7587 u119 119),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,Z4372⟩,⟨⟨Z1072,(R Z5523 u100 100),Z1072,Z1072⟩,⟨(R u121 Z2117 121),Z6815,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339,Z4652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5070 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1424 90),(R Z5668 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 Z2444 127),Z7009,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3760⟩,⟨⟨(R u76 Z523 76),Z5220,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1734,Z5780,Z1734,Z1734⟩,⟨(R Z2664 u119 119),(R Z7357 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z4116⟩,⟨⟨(R u1 Z825 1),(R Z5448 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1955,Z6718,Z1955,Z1955⟩,⟨(R u121 Z2961 121),(R Z7647 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4470 u100 100)⟩,⟨⟨Z1114,Z5560,Z1114,Z1114⟩,⟨Z2189,(R Z6845 u28 28),Z2189,Z2189⟩,Z3458,Z4714⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5124 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1487,(R Z5687 u100 100),Z1487,Z1487⟩,⟨Z2495,(R Z7075 u74 74),Z2495,Z2495⟩,Z3805⟩,⟨⟨Z631,(R Z5254 u100 100),Z631,Z631⟩,⟨Z1773,Z5819,Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z7436,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4196⟩,⟨⟨(R u90 Z895 90),Z5468,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1975,(R Z6745 u74 74),Z1975,Z1975⟩,⟨(R u121 Z3047 121),(R Z7743 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4514⟩,⟨⟨Z1195,(R Z5591 u100 100),Z1195,Z1195⟩,⟨(R u108 Z2271 108),(R (R Z6883 u52 52) u119 119),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3589,Z4960⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5146 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R Z7147 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3841⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5285,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1831,Z5850,Z1831,Z1831⟩,⟨(R u126 Z2818 126),(R Z7491 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4328⟩,⟨⟨Z969,Z5492,Z969,Z969⟩,⟨Z2058,Z6782,Z2058,Z2058⟩,⟨(R u126 Z3207 126),(R Z7821 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4576⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z5615,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2323,(R (R Z6900 u74 74) u119 119),Z2323,Z2323⟩,Z3635,(R Z4996 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1375,(R Z5655 u100 100),Z1375,Z1375⟩,⟨(R u126 Z2394 126),(R Z6969 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3719⟩,⟨⟨(R u65 Z427 65),(R Z5180 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),Z5758,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u122 122),Z7294,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z4068⟩,⟨⟨Z774,(R Z5431 u100 100),Z774,Z774⟩,⟨Z1923,Z6497,Z1923,Z1923⟩,⟨(R u57 Z2935 57),(R Z7592 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4396⟩,⟨⟨Z1076,(R Z5527 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R Z6827 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3413,Z4666⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5097 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1433 90),(R Z5673 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2463,(R Z7037 u74 74),Z2463,Z2463⟩,Z3776⟩,⟨⟨(R u76 Z578 76),(R Z5235 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1746,Z5786,Z1746,Z1746⟩,⟨Z2697,(R Z7375 u52 52),Z2697,Z2697⟩,(R Z4146 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5452 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1960,Z6723,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7671 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4478 u100 100)⟩,⟨⟨(R Z1124 u94 94),Z5570,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2210 u44 44),Z6856,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3512,(R Z4907 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5129 u84 84) u100 100),Z290,Z290⟩,⟨(R Z1499 u125 125),(R Z5691 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),(R (R Z7097 u28 28) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z644,Z5259,Z644,Z644⟩,⟨(R (R Z1791 u3 3) u39 39),Z5830,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z7445 u28 28),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,Z4210⟩,⟨⟨(R u90 Z908 90),Z5473,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2012 71),Z6751,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7752 u28 28) u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4526⟩,⟨⟨(R u8 Z1202 8),(R Z5595 u100 100),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6887 u74 74),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3595,Z4968⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5154 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5723,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z7156 u52 52) u74 74),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3860⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5292,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1876,Z5860,Z1876,Z1876⟩,⟨(R (R (R Z2851 u23 23) u39 39) u63 63),Z7517,(R (R (R Z2851 u23 23) u39 39) u63 63),(R (R (R Z2851 u23 23) u39 39) u63 63)⟩,Z4338⟩,⟨⟨Z982,Z5497,Z982,Z982⟩,⟨(R (R Z2078 u72 72) u100 100),Z6787,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R Z7835 u52 52),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,Z4592⟩,⟨⟨(R u121 Z1279 121),Z5623,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z6922 u28 28),Z2334,Z2334⟩,Z3651,(R Z5000 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5049,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,(R Z5659 u100 100),Z1388,Z1388⟩,⟨(R (R Z2423 u15 15) u39 39),Z6986,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3737⟩,⟨⟨Z447,(R Z5188 u84 84),Z447,Z447⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z7299,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4082⟩,⟨⟨(R u76 Z797 76),Z5439,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6529 u119 119),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z7605,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4412⟩,⟨⟨Z1088,Z5533,Z1088,Z1088⟩,⟨Z2136,Z6833,Z2136,Z2136⟩,Z3424,Z4682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5103 u84 84) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1461,(R Z5677 u100 100),Z1461,Z1461⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7059 u74 74),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3783⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5245,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1758,Z5800,Z1758,Z1758⟩,⟨(R (R Z2715 u84 84) u100 100),Z7404,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5458,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1965,(R Z6731 u74 74),Z1965,Z1965⟩,⟨(R u57 Z3020 57),(R Z7694 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4488 u100 100)⟩,⟨⟨(R u71 Z1158 71),Z5579,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2220 108),Z6863,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3528,(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z5133 u84 84) u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u127 Z1583 127),(R Z5696 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2522 57),(R Z7120 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3829⟩,⟨⟨Z650,Z5268,Z650,Z650⟩,⟨Z1808,Z5838,Z1808,Z1808⟩,⟨(R u126 Z2803 126),(R (R Z7452 u28 28) u119 119),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4222⟩,⟨⟨Z917,Z5477,Z917,Z917⟩,⟨Z2030,Z6757,Z2030,Z2030⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7761 u28 28) u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4542⟩,⟨⟨Z1223,Z5602,Z1223,Z1223⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6891 u28 28) u74 74),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3614,Z4985⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5161 u84 84),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1640,Z5734,Z1640,Z1640⟩,⟨Z2589,Z7173,Z2589,Z2589⟩,Z3864⟩,⟨⟨(R u71 Z733 71),Z5300,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1899,(R Z6029 u74 74),Z1899,Z1899⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7526 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4348⟩,⟨⟨Z1032,Z5503,Z1032,Z1032⟩,⟨Z2083,Z6794,Z2083,Z2083⟩,Z3317,Z4616⟩,⟨⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5632,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2345 u125 125),Z6933,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3665,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5027,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1355,Z5641,Z1355,Z1355⟩,⟨(R u126 Z2382 126),Z6938,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3707⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5168 u84 84),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u1 Z1663 1),Z5744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,(R Z7238 u28 28),Z2599,Z2599⟩,Z3875⟩,⟨⟨(R u71 Z745 71),Z5308,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1909,Z6281,Z1909,Z1909⟩,⟨Z2920,(R Z7578 u28 28),Z2920,Z2920⟩,Z4360⟩,⟨⟨Z1058,Z5519,Z1058,Z1058⟩,⟨(R u57 Z2102 57),Z6810,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3333,Z4642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5063 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1393,(R Z5665 u100 100),Z1393,Z1393⟩,⟨(R u127 Z2439 127),(R Z6996 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3757⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5216,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1724,Z5776,Z1724,Z1724⟩,⟨(R Z2660 u119 119),(R Z7343 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z4098⟩,⟨⟨(R u1 Z814 1),(R Z5445 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,Z6715,Z1952,Z1952⟩,⟨(R u121 Z2955 121),Z7613,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4442⟩,⟨⟨Z1103,Z5549,Z1103,Z1103⟩,⟨(R u108 Z2164 108),(R Z6841 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3441,Z4702⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5116 u84 84),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5683 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2489,(R (R Z7072 u28 28) u74 74),Z2489,Z2489⟩,Z3792⟩,⟨⟨Z609,(R Z5251 u100 100),Z609,Z609⟩,⟨Z1763,Z5812,Z1763,Z1763⟩,⟨Z2735,Z7418,Z2735,Z2735⟩,(R Z4180 u84 84)⟩,⟨⟨Z877,Z5465,Z877,Z877⟩,⟨Z1972,(R Z6740 u74 74),Z1972,Z1972⟩,⟨(R u57 Z3034 57),(R Z7738 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4502 u100 100)⟩,⟨⟨(R u71 Z1172 71),(R Z5588 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,(R Z6876 u52 52),Z2232,Z2232⟩,Z3574,Z4933⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5141 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u127 Z1594 127),(R Z5703 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2544 121),(R (R Z7130 u28 28) u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3837⟩,⟨⟨Z657,Z5279,Z657,Z657⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R u126 Z2813 126),(R Z7472 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4320⟩,⟨⟨(R Z966 u84 84),Z5486,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u8 Z2048 8),(R Z6769 u28 28),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u108 Z3117 108),(R Z7810 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4566⟩,⟨⟨Z1235,Z5610,Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6896 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3619,(R Z4993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5038,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1364 u28 28),Z5650,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),(R Z6961 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨(R u1 Z392 1),(R Z5175 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),Z5750,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u122 122),Z7267,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3879⟩,⟨⟨(R u71 Z751 71),Z5424,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1920,(R Z6441 u52 52),Z1920,Z1920⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z7589 u28 28),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,(R Z4374 u100 100)⟩,⟨⟨Z1073,(R Z5524 u100 100),Z1073,Z1073⟩,⟨(R u121 Z2119 121),(R Z6816 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,Z4654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5071 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z1426 76),(R Z5669 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 Z2446 127),(R Z7014 u52 52),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3762⟩,⟨⟨(R u76 Z529 76),(R Z5223 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1735,Z5781,Z1735,Z1735⟩,⟨(R Z2665 u119 119),(R Z7359 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5449 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1956,Z6719,Z1956,Z1956⟩,⟨(R u121 Z2962 121),(R Z7649 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4472 u100 100)⟩,⟨⟨Z1115,Z5564,Z1115,Z1115⟩,⟨Z2202,(R (R Z6846 u28 28) u52 52),Z2202,Z2202⟩,Z3495,Z4716⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5125 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5688 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2498 108),(R Z7077 u74 74),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3806⟩,⟨⟨Z632,(R Z5255 u100 100),Z632,Z632⟩,⟨(R (R Z1787 u3 3) u39 39),Z5821,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2764,Z7437,Z2764,Z2764⟩,Z4200⟩,⟨⟨Z897,Z5469,Z897,Z897⟩,⟨Z1976,(R (R Z6746 u52 52) u74 74),Z1976,Z1976⟩,⟨(R u121 Z3048 121),(R (R Z7746 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4516⟩,⟨⟨(R u8 Z1196 8),(R Z5592 u100 100),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6884 u74 74),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3591,Z4962⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5150 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5714,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2551 121),(R (R Z7150 u52 52) u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩,⟨⟨Z680,Z5286,Z680,Z680⟩,⟨(R (R Z1839 u44 44) u52 52),Z5855,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2821,(R Z7499 u52 52),Z2821,Z2821⟩,Z4332⟩,⟨⟨Z971,Z5494,Z971,Z971⟩,⟨Z2059,(R Z6783 u28 28),Z2059,Z2059⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7825 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4578⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5617,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2325,Z6901,Z2325,Z2325⟩,Z3644,(R Z4997 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5045,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1376,(R Z5656 u100 100),Z1376,Z1376⟩,⟨Z2396,Z6974,Z2396,Z2396⟩,Z3722⟩,⟨⟨(R u65 Z430 65),(R Z5181 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z5759,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7295,Z2613,Z2613⟩,(R Z4074 u100 100)⟩,⟨⟨(R u76 Z785 76),Z5433,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1924,Z6509,Z1924,Z1924⟩,⟨(R u57 Z2936 57),(R Z7594 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4400⟩,⟨⟨Z1077,(R Z5528 u100 100),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z6829 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415,Z4668⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5098 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5674 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7055 u74 74),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5237,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1755,Z5789,Z1755,Z1755⟩,⟨Z2703,(R Z7386 u52 52),Z2703,Z2703⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5454,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,Z6724,Z1961,Z1961⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7689 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4480 u100 100)⟩,⟨⟨(R Z1126 u94 94),Z5574,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2212 u44 44),Z6858,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3515,(R (R Z4909 u84 84) u100 100)⟩⟩,⟨⟨⟨Z291,(R (R Z5130 u84 84) u100 100),Z291,Z291⟩,⟨Z1553,(R Z5693 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z7100 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨Z646,Z5262,Z646,Z646⟩,⟨Z1802,Z5832,Z1802,Z1802⟩,⟨(R Z2770 u125 125),(R Z7446 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4212⟩,⟨⟨Z909,Z5474,Z909,Z909⟩,⟨(R u71 Z2016 71),Z6753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),(R (R Z7753 u28 28) u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4528⟩,⟨⟨Z1210,(R Z5596 u100 100),Z1210,Z1210⟩,⟨(R u108 Z2280 108),(R Z6888 u74 74),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3596,Z4973⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5155 u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5728,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7164 u74 74),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3861⟩,⟨⟨(R Z702 u94 94),Z5294,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1879,Z5864,Z1879,Z1879⟩,⟨Z2878,(R Z7520 u52 52),Z2878,Z2878⟩,Z4340⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5499,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6788,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4594⟩,⟨⟨(R u121 Z1280 121),Z5626,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6923,Z2336,Z2336⟩,Z3653,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5051,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,(R Z5660 u100 100),Z1389,Z1389⟩,⟨(R u127 Z2430 127),(R Z6990 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3738⟩,⟨⟨Z458,(R Z5190 u84 84),Z458,Z458⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨(R Z2637 u52 52),Z7300,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4084⟩,⟨⟨Z800,Z5440,Z800,Z800⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6549 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7606,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4416⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5534,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2145,Z6834,Z2145,Z2145⟩,Z3425,Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5109 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1464,(R Z5678 u100 100),Z1464,Z1464⟩,⟨(R u108 Z2481 108),(R Z7060 u74 74),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3784⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5247 u100 100),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1759 u100 100),Z5804,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7406,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5459,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,(R Z6732 u74 74),Z1966,Z1966⟩,⟨(R u57 Z3021 57),(R (R Z7695 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z1161 71),Z5581,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2222 108),Z6864,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3530,(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z5134 u84 84) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u127 Z1586 127),(R Z5698 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2535 121),(R Z7121 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨Z651,Z5270,Z651,Z651⟩,⟨(R Z1813 u100 100),Z5839,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2806 126),Z7461,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4228⟩,⟨⟨Z919,Z5478,Z919,Z919⟩,⟨Z2041,Z6759,Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7762 u28 28) u119 119),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4548⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z5604,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6892 u74 74),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3615,Z4986⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R Z5163 u84 84),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1649,Z5736,Z1649,Z1649⟩,⟨Z2590,Z7194,Z2590,Z2590⟩,Z3866⟩,⟨⟨(R u71 Z736 71),Z5301,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1900,Z6053,Z1900,Z1900⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7529 u28 28) u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4352⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5504,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2086 57),Z6795,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319,Z4622⟩,⟨⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5634,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R Z2346 u125 125),Z6934,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3668,Z5017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5032,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1358,Z5644,Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6939,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5170 u84 84),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u1 Z1666 1),Z5745,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z7243,Z2602,Z2602⟩,Z3876⟩,⟨⟨(R u71 Z746 71),Z5310,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1911,Z6305,Z1911,Z1911⟩,⟨Z2923,Z7582,Z2923,Z2923⟩,Z4362⟩,⟨⟨Z1067,(R Z5521 u100 100),Z1067,Z1067⟩,⟨(R u121 Z2112 121),Z6811,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3335,Z4644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5066 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1421 90),(R Z5666 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 Z2441 127),(R Z6998 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3758⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5218,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨(R Z2661 u119 119),(R Z7351 u52 52),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z4102⟩,⟨⟨(R u1 Z817 1),(R Z5446 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,Z6716,Z1953,Z1953⟩,⟨(R u121 Z2956 121),(R Z7616 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4462⟩,⟨⟨Z1105,Z5553,Z1105,Z1105⟩,⟨(R u108 Z2173 108),(R Z6842 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3445,Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5117 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1484,(R Z5684 u100 100),Z1484,Z1484⟩,⟨(R u108 Z2491 108),(R Z7073 u74 74),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3801⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5252 u100 100),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1764 u100 100),Z5814,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7421 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4182 u84 84)⟩,⟨⟨Z880,Z5466,Z880,Z880⟩,⟨Z1973,(R Z6741 u74 74),Z1973,Z1973⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7739 u28 28) u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4506 u100 100)⟩,⟨⟨Z1182,(R Z5589 u100 100),Z1182,Z1182⟩,⟨Z2241,(R Z6877 u119 119),Z2241,Z2241⟩,Z3575,Z4935⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5142 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u127 Z1595 127),(R Z5705 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2547 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3839⟩,⟨⟨Z663,Z5282,Z663,Z663⟩,⟨Z1822,Z5847,Z1822,Z1822⟩,⟨(R u126 Z2815 126),(R Z7481 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z967 u84 84),Z5488,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u8 Z2049 8),Z6779,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7815 u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,Z4568⟩,⟨⟨(R u57 Z1248 57),Z5613,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6898 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620,(R Z4994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1365 u28 28),(R Z5653 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),Z6965,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716⟩,⟨⟨(R u1 Z398 1),(R Z5176 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),Z5754,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u122 122),(R Z7270 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3881⟩,⟨⟨Z758,Z5425,Z758,Z758⟩,⟨Z1921,Z6469,Z1921,Z1921⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z7590 u28 28),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩,(R Z4376 u100 100)⟩,⟨⟨Z1074,(R Z5525 u100 100),Z1074,Z1074⟩,⟨(R u121 Z2121 121),Z6818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355,Z4660⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5090 u84 84) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1427,(R Z5670 u100 100),Z1427,Z1427⟩,⟨Z2449,Z7016,Z2449,Z2449⟩,Z3763⟩,⟨⟨Z545,Z5229,Z545,Z545⟩,⟨Z1743,Z5783,Z1743,Z1743⟩,⟨Z2693,(R (R Z7360 u28 28) u52 52),Z2693,Z2693⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5450 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4474 u100 100)⟩,⟨⟨Z1118,Z5566,Z1118,Z1118⟩,⟨Z2207,(R (R Z6847 u28 28) u119 119),Z2207,Z2207⟩,Z3505,Z4722⟩⟩,⟨⟨⟨Z247,(R (R Z5127 u84 84) u100 100),Z247,Z247⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5689 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2504 u128 128),(R Z7079 u74 74),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3808⟩,⟨⟨Z635,(R Z5256 u100 100),Z635,Z635⟩,⟨(R (R Z1788 u3 3) u39 39),Z5823,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z7442 u52 52),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u90 Z899 90),Z5470,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2007 71),Z6749,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7747 u28 28) u119 119),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4518⟩,⟨⟨Z1197,(R Z5593 u100 100),Z1197,Z1197⟩,⟨(R u108 Z2274 108),(R Z6885 u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3593,Z4964⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5151 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5715,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z7153 u74 74),Z2556,Z2556⟩,Z3858⟩,⟨⟨Z693,Z5288,Z693,Z693⟩,⟨(R (R Z1843 u44 44) u52 52),Z5857,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2826,Z7504,Z2826,Z2826⟩,Z4334⟩,⟨⟨Z973,Z5495,Z973,Z973⟩,⟨Z2064,Z6785,Z2064,Z2064⟩,⟨(R u127 Z3256 127),(R Z7830 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4584⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z5619,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2330,Z6919,Z2330,Z2330⟩,Z3647,(R Z4998 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5047,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1378,(R Z5657 u100 100),Z1378,Z1378⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,Z3733⟩,⟨⟨(R u65 Z431 65),(R Z5185 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),Z5761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,(R Z7297 u28 28),Z2630,Z2630⟩,(R Z4076 u100 100)⟩,⟨⟨(R u76 Z790 76),Z5436,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1928,Z6513,Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4404⟩,⟨⟨Z1079,(R Z5529 u100 100),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3418,Z4674⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5099 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1439 76),(R Z5675 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7056 u74 74),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5241,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1756,Z5794,Z1756,Z1756⟩,⟨(R Z2713 u100 100),Z7398,(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5455,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,Z6726,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4484 u100 100)⟩,⟨⟨(R Z1127 u94 94),Z5575,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2216 108),(R Z6861 u52 52),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3521,(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5131 u84 84) u100 100),Z293,Z293⟩,⟨Z1554,(R Z5694 u100 100),Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z7102 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3827⟩,⟨⟨Z647,Z5264,Z647,Z647⟩,⟨Z1803,Z5833,Z1803,Z1803⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7448 u28 28),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z4216⟩,⟨⟨(R u90 Z910 90),Z5475,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2018 71),(R Z6754 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),(R Z7754 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4530⟩,⟨⟨Z1212,Z5598,Z1212,Z1212⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6889 u74 74),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3611,Z4977⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5158 u84 84),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5730,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),(R (R Z7165 u52 52) u74 74),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3862⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5296,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5866,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2888,(R Z7523 u28 28),Z2888,Z2888⟩,Z4342⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5500,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6790,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z4596⟩,⟨⟨(R u90 Z1316 90),Z5628,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2342 u125 125),Z6924,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3656,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1390,(R Z5661 u100 100),Z1390,Z1390⟩,⟨(R u127 Z2433 127),(R Z6992 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3739⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5210 u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1712,Z5770,Z1712,Z1712⟩,⟨Z2642,(R Z7322 u28 28),Z2642,Z2642⟩,Z4086⟩,⟨⟨(R u76 Z803 76),Z5441,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6653,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7607,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4422 u100 100)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5536,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6837 u52 52),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3427,Z4696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5112 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5680 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2482,(R Z7061 u74 74),Z2482,Z2482⟩,Z3786⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R Z5248 u100 100),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R Z1760 u100 100),Z5805,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7412,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5460,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R Z6733 u74 74),Z1968,Z1968⟩,⟨(R u57 Z3022 57),(R Z7710 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4492 u100 100)⟩,⟨⟨(R u71 Z1163 71),Z5582,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2223 108),(R Z6867 u52 52),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3531,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z5135 u84 84) u100 100),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u127 Z1588 127),(R Z5699 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2538 121),(R Z7123 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3832⟩,⟨⟨Z652,Z5273,Z652,Z652⟩,⟨(R Z1814 u100 100),Z5840,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2807 126),Z7463,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4246⟩,⟨⟨Z926,Z5479,Z926,Z926⟩,⟨Z2042,(R Z6762 u52 52),Z2042,Z2042⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z7768 u28 28) u52 52) u119 119),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4556⟩,⟨⟨(R (R Z1231 u72 72) u84 84),Z5606,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2295,(R Z6893 u74 74),Z2295,Z2295⟩,Z3616,Z4989⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5165 u84 84),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5738,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2593,Z7197,Z2593,Z2593⟩,Z3868⟩,⟨⟨(R u71 Z739 71),Z5304,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1902,Z6081,Z1902,Z1902⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7567,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4354⟩,⟨⟨Z1051,Z5506,Z1051,Z1051⟩,⟨(R u57 Z2089 57),(R Z6796 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321,Z4624⟩,⟨⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5636,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),Z6935,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3672,Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5034,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1361,Z5645,Z1361,Z1361⟩,⟨(R u126 Z2386 126),Z6941,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5172 u84 84),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u1 Z1672 1),Z5747,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R Z7246 u52 52),Z2605,Z2605⟩,Z3877⟩,⟨⟨(R u71 Z748 71),(R Z5419 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1914,(R Z6345 u119 119),Z1914,Z1914⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z7586 u52 52),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,Z4364⟩,⟨⟨Z1070,(R Z5522 u100 100),Z1070,Z1070⟩,⟨(R u121 Z2115 121),Z6813,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337,Z4650⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5067 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5667 u100 100),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u127 Z2443 127),(R (R Z6999 u28 28) u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3759⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5219,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1729,Z5779,Z1729,Z1729⟩,⟨Z2663,(R Z7353 u28 28),Z2663,Z2663⟩,Z4114⟩,⟨⟨(R u1 Z823 1),(R Z5447 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,Z6717,Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z7625 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4464⟩,⟨⟨Z1108,Z5557,Z1108,Z1108⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6843 u28 28),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3451,Z4710⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5121 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1485,(R Z5685 u100 100),Z1485,Z1485⟩,⟨(R u108 Z2493 108),(R Z7074 u74 74),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3803⟩,⟨⟨Z628,(R Z5253 u100 100),Z628,Z628⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7434 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4184 u84 84)⟩,⟨⟨Z887,Z5467,Z887,Z887⟩,⟨Z1974,(R Z6743 u74 74),Z1974,Z1974⟩,⟨(R u121 Z3046 121),(R Z7741 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4508 u100 100)⟩,⟨⟨Z1193,(R Z5590 u100 100),Z1193,Z1193⟩,⟨(R u108 Z2269 108),(R Z6881 u52 52),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3579,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5145 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1600,Z5710,Z1600,Z1600⟩,⟨(R u121 Z2548 121),(R Z7145 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5283,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1825,Z5848,Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z7490,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4324 u100 100)⟩,⟨⟨(R Z968 u84 84),Z5490,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u8 Z2050 8),Z6780,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7817 u52 52) u119 119),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4570⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5614,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6899 u52 52) u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3632,(R Z4995 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1372,(R Z5654 u100 100),Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6968,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3718⟩,⟨⟨(R u65 Z424 65),(R Z5178 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),Z5757,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u122 122),(R Z7285 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z4064⟩,⟨⟨(R u8 Z773 8),Z5429,(R u8 Z773 8),(R u8 Z773 8)⟩,⟨Z1922,(R Z6493 u28 28),Z1922,Z1922⟩,⟨(R u57 Z2933 57),(R Z7591 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4384⟩,⟨⟨Z1075,(R Z5526 u100 100),Z1075,Z1075⟩,⟨(R u121 Z2123 121),Z6822,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3412,Z4662⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5092 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5672 u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2454,(R Z7026 u119 119),Z2454,Z2454⟩,Z3775⟩,⟨⟨(R u76 Z577 76),Z5233,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1744,Z5784,Z1744,Z1744⟩,⟨Z2694,Z7372,Z2694,Z2694⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5451 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,(R Z6721 u28 28),Z1959,Z1959⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7665 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4476 u100 100)⟩,⟨⟨Z1121,Z5568,Z1121,Z1121⟩,⟨Z2209,Z6849,Z2209,Z2209⟩,Z3509,Z4724⟩⟩,⟨⟨⟨Z267,(R (R Z5128 u84 84) u100 100),Z267,Z267⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5690 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2507,(R Z7090 u74 74),Z2507,Z2507⟩,Z3821⟩,⟨⟨Z641,Z5258,Z641,Z641⟩,⟨(R (R Z1790 u3 3) u39 39),Z5826,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R (R Z2767 u119 119) u125 125),(R Z7444 u28 28),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u90 Z907 90),Z5471,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2010 71),Z6750,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7749 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,Z4520⟩,⟨⟨Z1200,(R Z5594 u100 100),Z1200,Z1200⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6886 u74 74),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3594,(R Z4967 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5153 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5718,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z7155 u74 74),Z2560,Z2560⟩,Z3859⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5290,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1871,Z5858,Z1871,Z1871⟩,⟨(R (R (R Z2850 u23 23) u39 39) u63 63),(R Z7512 u28 28),(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R (R Z2850 u23 23) u39 39) u63 63)⟩,Z4336⟩,⟨⟨Z976,Z5496,Z976,Z976⟩,⟨Z2070,Z6786,Z2070,Z2070⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R Z7832 u52 52) u119 119),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,Z4590⟩,⟨⟨(R u121 Z1274 121),Z5622,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,Z6920,Z2332,Z2332⟩,Z3649,(R Z4999 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5048,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1379,(R Z5658 u100 100),Z1379,Z1379⟩,⟨Z2402,(R Z6982 u28 28),Z2402,Z2402⟩,Z3735⟩,⟨⟨(R Z436 u74 74),(R Z5187 u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u65 Z1703 65),Z5764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7298,Z2632,Z2632⟩,Z4080⟩,⟨⟨(R u76 Z796 76),Z5437,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1937,(R Z6525 u52 52),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R (R Z7596 u28 28) u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4408⟩,⟨⟨Z1082,(R Z5530 u100 100),Z1082,Z1082⟩,⟨Z2131,Z6832,Z2131,Z2131⟩,Z3422,Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5100 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1458,(R Z5676 u100 100),Z1458,Z1458⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7058 u28 28) u74 74),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5244,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1757,Z5798,Z1757,Z1757⟩,⟨(R Z2714 u84 84),Z7400,(R Z2714 u84 84),(R Z2714 u84 84)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5456,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R Z6729 u52 52),Z1963,Z1963⟩,⟨Z3018,(R Z7692 u28 28),Z3018,Z3018⟩,(R Z4486 u100 100)⟩,⟨⟨(R Z1128 u94 94),Z5578,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 Z2217 108),(R Z6862 u119 119),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3527,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5132 u84 84) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u63 63),(R Z5695 u100 100),(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z1578 u15 15) u23 23) u63 63)⟩,⟨(R u57 Z2521 57),(R (R Z7105 u52 52) u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3828⟩,⟨⟨Z649,Z5266,Z649,Z649⟩,⟨Z1805,Z5835,Z1805,Z1805⟩,⟨(R u126 Z2800 126),(R (R Z7451 u28 28) u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4220⟩,⟨⟨(R Z913 u84 84),Z5476,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R (R Z7757 u28 28) u52 52),Z3071,Z3071⟩,Z4540⟩,⟨⟨Z1217,Z5599,Z1217,Z1217⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6890 u74 74),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3613,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5159 u84 84),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1637,Z5732,Z1637,Z1637⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7170 u52 52) u74 74),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3863⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5299,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5869,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7524 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4344⟩,⟨⟨Z1023,Z5501,Z1023,Z1023⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z6791 u52 52),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127),Z4610⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5630,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2344 u125 125),Z6925,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3663,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1391,(R Z5663 u100 100),Z1391,Z1391⟩,⟨(R u127 Z2435 127),(R Z6993 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3741⟩,⟨⟨(R Z462 u12 12),Z5212,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1718,Z5771,Z1718,Z1718⟩,⟨Z2647,Z7332,Z2647,Z2647⟩,Z4088⟩,⟨⟨(R Z808 u72 72),(R Z5443 u100 100),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6713 u74 74),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7610 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4426⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5539,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6839 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3428,Z4698⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5113 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5681 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),(R Z7069 u74 74),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3787⟩,⟨⟨Z599,(R Z5249 u100 100),Z599,Z599⟩,⟨(R Z1761 u100 100),Z5809,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7413 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,(R Z4176 u84 84)⟩,⟨⟨Z864,Z5462,Z864,Z864⟩,⟨Z1969,(R Z6737 u74 74),Z1969,Z1969⟩,⟨(R u57 Z3032 57),(R Z7725 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z1167 71),Z5584,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2224 108),(R Z6872 u52 52),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3534,(R Z4925 u100 100)⟩⟩,⟨⟨⟨Z298,(R (R Z5136 u84 84) u100 100),Z298,Z298⟩,⟨(R u127 Z1589 127),(R Z5700 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2541 121),(R (R Z7126 u52 52) u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨Z653,Z5274,Z653,Z653⟩,⟨(R Z1815 u100 100),Z5841,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2809 126),(R Z7466 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4248⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5482,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2044,Z6764,Z2044,Z2044⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7801 u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,Z4562⟩,⟨⟨(R (R Z1233 u72 72) u84 84),Z5608,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2310,(R Z6894 u74 74),Z2310,Z2310⟩,Z3617,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5166 u84 84),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5741,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2596,(R Z7200 u52 52),Z2596,Z2596⟩,Z3873⟩,⟨⟨(R u71 Z740 71),Z5305,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1903,Z6245,Z1903,Z1903⟩,⟨Z2916,(R Z7568 u28 28),Z2916,Z2916⟩,Z4356⟩,⟨⟨Z1053,(R Z5509 u100 100),Z1053,Z1053⟩,⟨(R u57 Z2095 57),(R Z6804 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3323,Z4634⟩,⟨⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5638,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),(R Z6936 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3675,Z5024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28737 ok28737)
