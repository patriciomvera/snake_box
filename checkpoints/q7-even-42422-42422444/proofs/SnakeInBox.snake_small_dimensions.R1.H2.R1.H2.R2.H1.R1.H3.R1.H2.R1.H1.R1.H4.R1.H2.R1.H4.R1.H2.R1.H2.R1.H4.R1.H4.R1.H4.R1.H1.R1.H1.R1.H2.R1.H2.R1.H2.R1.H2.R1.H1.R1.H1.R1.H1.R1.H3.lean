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
private def s22451 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136354072559656) (lf 90117) (lf 90117)) (node (lf 102815948431523) (lf 747672307484491784) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898670284) (lf 7231916398394055458848) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3195179)) (node (node (lf 112711552868493) (lf 8855473083357955145782) (lf 112711552868493) (lf 112711552868493)) (node (lf 1532083) (lf 7010555456314998652936) (lf 1532083) (lf 1532083)) (node (lf 15101321435) (lf 127555698245674) (lf 15101321435) (lf 15101321435)) (lf 3539321)) (node (node (lf 1237015) (lf 1117012567241195584) (lf 1237015) (lf 1237015)) (node (lf 106115624272032) (lf 7305703363693911605260) (lf 106115624272032) (lf 106115624272032)) (lf 136904835916005) (lf 128655745875975)) (node (node (lf 10625756950164884652048) (lf 1117021365481701472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634004080183119200394) (lf 127556636950548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941725) (lf 7527136358968959959068))) (node (node (node (lf 1597575) (lf 1008908582655885356) (lf 1597575) (lf 1597575)) (node (lf 1351104630041640972) (lf 7010438362724686807048) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 22817710148) (lf 1044943975939096608) (lf 22817710148) (lf 22817710148)) (lf 3440961)) (node (node (lf 1302673) (lf 123157785346120) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 7674701293364533772296) (lf 105015777091763) (lf 105015777091763)) (node (lf 193520556703776) (lf 1044942877501194288) (lf 193520556703776) (lf 193520556703776)) (lf 102265051504668)) (node (node (lf 102815008792731) (lf 125358956118088) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042021443) (lf 936825695689637900) (lf 55531042021443) (lf 55531042021443)) (lf 15906726117) (lf 1026932874287022156)) (node (node (lf 11476967587) (lf 114359276273686) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871693) (lf 7231871356900223533078) (lf 130305886871693) (lf 130305886871693)) (lf 3547567) (lf 1053967667600064540))) (node (node (node (lf 4630683653) (lf 9150593961442522431532) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 828750301493461000) (lf 4228259887) (lf 4228259887)) (node (lf 15101255893) (lf 127555698196516) (lf 15101255893) (lf 15101255893)) (lf 3391821)) (node (node (lf 3288473613) (lf 128657089052756) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 792710503452540940) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 127556637884486) (lf 15504007363) (lf 15504007363)) (lf 15704612904)) (node (node (lf 18143888187405) (lf 1117024657037197384) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 936836688792256532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317723713616) (lf 1035953267681312868)) (node (node (lf 15369347237) (lf 15570616358) (lf 15369347237) (lf 15369347237)) (node (lf 7449747535) (lf 1044942875756363798) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 112162668904488))) (node (node (node (lf 9740061023700435124228) (lf 918834384642572342) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446953) (lf 6272640657369000624136) (lf 62126769446953) (lf 62126769446953)) (node (lf 990912328639266970) (lf 936849888703545382) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457383)) (node (node (lf 14027071633) (lf 128658297012326) (lf 14027071633) (lf 14027071633)) (node (lf 12819325111) (lf 7305631306099873546252) (lf 12819325111) (lf 12819325111)) (node (lf 1062977070778040516) (lf 1044957172494745668) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 1116992772475125814)) (node (node (lf 4228112407) (lf 128657491918932) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489704943750) (lf 891809487940616212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 135255098540210) (lf 7527046286976412385308)) (node (node (lf 819750800901554310) (lf 630578715964833800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395977) (lf 7674728324857902694426) (lf 53331750395977) (lf 53331750395977)) (lf 3277083) (lf 125351037042728)))) (node (node (node (node (lf 286731) (lf 128658162090024) (lf 286731) (lf 286731)) (node (lf 129205167022243) (lf 891787497707831304) (lf 129205167022243) (lf 129205167022243)) (node (lf 1080987069898653840) (lf 891813892027105312) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3391789)) (node (node (lf 6346382602072256233604) (lf 105565599105088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 1044931879700398088) (lf 12550824099) (lf 12550824099)) (node (lf 14967070935) (lf 1044949474168406058) (lf 14967070935) (lf 14967070935)) (lf 3383707)) (node (node (lf 14429642899) (lf 1080992566315188288) (lf 14429642899) (lf 14429642899)) (node (lf 13356277955) (lf 882806691430170636) (lf 13356277955) (lf 13356277955)) (lf 1117024664621465828) (lf 117656804573256)) (node (node (lf 10805813393) (lf 1117021365750136932) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921869) (lf 999913472794427412) (lf 44535388921869) (lf 44535388921869)) (lf 2015422) (lf 9150449837458353291292))) (node (node (node (lf 1335443) (lf 9150449846254446313516) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1044917586049024008) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960574963908) (lf 828753601907441700) (lf 120960574963908) (lf 120960574963908)) (lf 3547567)) (node (node (lf 1433739) (lf 131953878499400) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 1044942874816839688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321377) (lf 1044949474571059248) (lf 15101321377) (lf 15101321377)) (lf 119857237516316)) (node (node (lf 120409073885339) (lf 136354072559688) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 936831191234035732) (lf 55531042086981) (lf 55531042086981)) (lf 16175177933) (lf 1035944471588290644)) (node (node (lf 12013854883) (lf 96767761055776) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 7231916392896497319958) (lf 121510062301325) (lf 121510062301325)) (lf 3260681) (lf 1080992563899269148))) (node (node (node (lf 13221601413) (lf 1080992564973010988) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 7453205256490795139080) (lf 7449468967) (lf 7449468967)) (node (lf 1843413) (lf 7453376408669798318116) (lf 1843413) (lf 1843413)) (lf 3391829)) (node (node (lf 5435957257) (lf 125358956822628) (lf 5435957257) (lf 5435957257)) (node (lf 104466155454618) (lf 936825693675880460) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 999913478834339920) (lf 1876069) (lf 1876069)) (lf 102266125246508)) (node (node (lf 121506572230797) (lf 1053959974239780940) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 891802890870751252) (lf 47834058006599) (lf 47834058006599)) (lf 132507057856689) (lf 1080990363466727526)) (node (node (lf 1368103) (lf 15570698288) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 7674755344256643710998) (lf 6375989319) (lf 6375989319)) (lf 3227925) (lf 125356808634408))) (node (node (node (lf 221195) (lf 1116992771199664182) (lf 221195) (lf 221195)) (node (lf 132503030849709) (lf 7231871349203642138632) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853149) (lf 8191237165519779430438) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 1812127763) (lf 1117024661466447984) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 1044923083875680268) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1044957172628963398) (lf 1892455) (lf 1892455)) (lf 116560715931732)) (node (node (lf 12819112095) (lf 9150611997831264501844) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 108863999754260) (lf 44535120437257) (lf 44535120437257)) (lf 2023655) (lf 9150359765465805717532)) (node (node (lf 26940786663461) (lf 6124949611188743929864) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 6272631663363885400096) (lf 53331750363153) (lf 53331750363153)) (lf 3244321) (lf 954875276826345512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024657037197352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 127552475791368) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 7305766425083811184672) (lf 14295916691) (lf 14295916691)) (lf 3359031)) (node (node (lf 647185) (lf 1026926280639807552) (lf 647185) (lf 647185)) (node (lf 1507506) (lf 891813890416492552) (lf 1507506) (lf 1507506)) (node (lf 14967038111) (lf 891813893100847152) (lf 14967038111) (lf 14967038111)) (lf 105562176487435)) (node (node (lf 1515671) (lf 1026932871938015304) (lf 1515671) (lf 1515671)) (node (lf 13624729795) (lf 8191210129628363997196) (lf 13624729795) (lf 13624729795)) (lf 136355549880548) (lf 123154362794056)) (node (node (lf 12953329809) (lf 15570370568) (lf 12953329809) (lf 12953329809)) (node (lf 114912724082885) (lf 7231817313704694988822) (lf 114912724082885) (lf 114912724082885)) (lf 3162371) (lf 1053954473460334620))) (node (node (node (lf 872488965) (lf 128654403764268) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 828747002958528520) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967038163) (lf 828759099465662500) (lf 14967038163) (lf 14967038163)) (lf 3260743)) (node (node (lf 1695879) (lf 1008918479200059468) (lf 1695879) (lf 1695879)) (node (lf 1515703) (lf 1044946173351772168) (lf 1515703) (lf 1515703)) (node (lf 123709890896033) (lf 891820490707484740) (lf 123709890896033) (lf 123709890896033)) (lf 100064618266664)) (node (node (lf 8043492070650799079562) (lf 1035953265466703944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377247941) (lf 882790193923571732) (lf 125908377247941) (lf 125908377247941)) (lf 15906480301) (lf 1008923973335646294)) (node (node (lf 1351717) (lf 15570567200) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 882806692101259286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195149) (lf 864785690750451752))) (node (node (node (lf 188423) (lf 954865387798429750) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 720650714552205320) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350219) (lf 1044949473765752868) (lf 122610379350219) (lf 122610379350219)) (lf 3318163)) (node (node (lf 9731940489) (lf 136354073100408) (lf 9731940489) (lf 9731940489)) (node (lf 35738356211743) (lf 6125012663782550487052) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848296484) (lf 8191237178713918963774) (lf 195719848296484) (lf 195719848296484)) (lf 100064618414134)) (node (node (lf 120956816408716) (lf 1053965471798001740) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821735768159698950) (lf 882796790993436692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132506990739632) (lf 774704900767809564)) (node (node (lf 56628003282983) (lf 114362363281476) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448519) (lf 828750302701420570) (lf 14027448519) (lf 14027448519)) (lf 3211543) (lf 105557948629032))) (node (node (node (lf 1269899) (lf 1053959972763385910) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 8191102041038283653128) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804045) (lf 8191246172719034187814) (lf 14832804045) (lf 14832804045)) (lf 3482023)) (node (node (lf 14161240211) (lf 1116998268757803072) (lf 14161240211) (lf 14161240211)) (node (lf 1441187619047604256) (lf 7674584201973245181964) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 128108608643271) (lf 125356808953956)) (node (node (lf 14966579355) (lf 128657894621280) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 909834881834975252) (lf 120410282221763) (lf 120410282221763)) (lf 2039929) (lf 918836589034569756)) (node (node (lf 1333091880732508196) (lf 7453115184498247565320) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 101553901350691461298487312) (lf 7674584212968361459744) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227941) (lf 128656551280680)))) (node (node (node (node (lf 1335429) (lf 9150404810258172526636) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 6051207670890045292552) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 8191237162221244547104) (lf 14698569923) (lf 14698569923)) (lf 3309887)) (node (node (lf 647215) (lf 112162668904520) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 127555697967112) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818512) (lf 7305793455477668479024) (lf 193520556818512) (lf 193520556818512)) (lf 14630838283)) (node (node (lf 101165808402568) (lf 119860995194952) (lf 101165808402568) (lf 101165808402568)) (node (lf 15235375299) (lf 7674737324360576057356) (lf 15235375299) (lf 15235375299)) (lf 129758144315562) (lf 131950455947336)) (node (node (lf 2617548835) (lf 12349177868) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 7674566193072293806102) (lf 121509793849541) (lf 121509793849541)) (lf 3318163) (lf 128657491460124))) (node (node (node (lf 1409392645) (lf 8855392013067104190508) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 6051252706886319079432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967038103) (lf 1044931881579446308) (lf 14967038103) (lf 14967038103)) (lf 3195211)) (node (node (lf 7600842271574581133446) (lf 1117004870257147980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711688377) (lf 936823496666382344) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 107764488454212) (lf 15772459235) (lf 15772459235)) (lf 117656804573224)) (node (node (lf 1286173) (lf 128658296324168) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 747685501624123412) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1648379043718479918) (lf 1026943869403299936)) (node (node (lf 11611185315) (lf 104464745218086) (lf 11611185315) (lf 11611185315)) (node (lf 8707854107422429315212) (lf 7305793441184017317910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3162383) (lf 1116987273641295912))) (node (node (node (lf 1237127) (lf 864791188845625398) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 7010501413119470108680) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 7674638259462424887334) (lf 122610245001371) (lf 122610245001371)) (lf 3490145)) (node (node (lf 10805715081) (lf 1117015865373425760) (lf 10805715081) (lf 10805715081)) (node (lf 12953575611) (lf 6125039685380314759180) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132933) (lf 1044943978355015748) (lf 130307766132933) (lf 130307766132933)) (lf 128655075369014)) (node (node (lf 4228128799) (lf 1053968770332934220) (lf 4228128799) (lf 4228128799)) (node (lf 963883583311200390) (lf 127554489204756) (lf 963883583311200390) (lf 963883583311200390)) (lf 2023603) (lf 128653329760284)) (node (node (lf 56628540137507) (lf 122059750096976) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 7305658335394219212826) (lf 14966972615) (lf 14966972615)) (lf 3326231) (lf 1116998268757737512))) (node (node (node (lf 42334217805837) (lf 1053965470321606710) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855301943827497320592) (lf 7231889363602151653384) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 1044949473899970598) (lf 1826911) (lf 1826911)) (lf 3424633)) (node (node (lf 1243008891726479364) (lf 1053959973434474560) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115691389089) (lf 7674593209172499939340) (lf 106115691389089) (lf 106115691389089)) (lf 1108013067185963174) (lf 131953878720624)) (node (node (lf 1318945) (lf 1053967672163467360) (lf 1318945) (lf 1318945)) (node (lf 129206509461699) (lf 107759522054164) (lf 129206509461699) (lf 129206509461699)) (lf 3080313) (lf 128655343976476)) (node (node (lf 10994466657705893576714) (lf 630578722004631560) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353741) (lf 7674593220167616217120) (lf 132506252353741) (lf 132506252353741)) (lf 3309863) (lf 128657088217128))))) (node (node (node (node (node (lf 155653) (lf 128657893621800) (lf 155653) (lf 155653)) (node (lf 129204227498147) (lf 792708304429285384) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322190992) (lf 7674638256163890004000) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244331)) (node (node (lf 95118293049477) (lf 1080992565644099638) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 7231916385199915925512) (lf 1466531) (lf 1466531)) (node (lf 15101321431) (lf 1044942877098541098) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 1053965470992695360) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115221553312) (lf 7674638245168773726220) (lf 106115221553312) (lf 106115221553312)) (lf 136905372803303) (lf 128655745875979)) (node (node (lf 10625756967207516225552) (lf 9150666047623862812768) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8634058124478226456714) (lf 108859033698324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1933532) (lf 7822284264148849655836))) (node (node (node (lf 1204363) (lf 128655344107564) (lf 1204363) (lf 1204363)) (node (lf 1351106279510409228) (lf 7231799291609604079624) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 22817710100) (lf 7674755349754201849888) (lf 22817710100) (lf 22817710100)) (lf 3473729)) (node (node (lf 1433745) (lf 125356808634440) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 7453367386077380771848) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321437) (lf 7674737344151785357360) (lf 15101321437) (lf 15101321437)) (lf 85770967253020)) (node (node (lf 120407194837147) (lf 126458467762248) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 1044957168736649228) (lf 46734412161093) (lf 46734412161093)) (lf 15906726093) (lf 1035940073541779532)) (node (node (lf 12013838499) (lf 15570485270) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 7305658333195195957270) (lf 121510062301381) (lf 121510062301381)) (lf 3178761) (lf 9150611967044938924060))) (node (node (node (lf 9463472261) (lf 1053967668673806380) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 7010483398720960593928) (lf 7449485359) (lf 7449485359)) (node (lf 1761493) (lf 7305766427282834440228) (lf 1761493) (lf 1761493)) (lf 3178833)) (node (node (lf 5435957261) (lf 1080980471284629588) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 882782497342128140) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 108864000081990) (lf 15504007331) (lf 15504007331)) (lf 131950455947304)) (node (node (lf 1279039888305635348) (lf 8265096220299510841420) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026937276964839556) (lf 999887084514967572) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 202317723713584) (lf 1035953267949748324)) (node (node (lf 125905692565637) (lf 11140972582) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 7674737329858134196246) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 116560715481128))) (node (node (node (lf 9740205138888510980100) (lf 119858981830710) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91882494582086001678942224) (lf 6494001586253917896712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305051) (lf 127555698212902) (lf 15101305051) (lf 15101305051)) (lf 3162479)) (node (node (lf 14027202705) (lf 1080990366889279590) (lf 14027202705) (lf 14027202705)) (node (lf 12819325103) (lf 7453205258689818394636) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 127556503060548) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 105565599653952)) (node (node (lf 6375596055) (lf 8412724220483030745172) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 909823886718533652) (lf 44535120453701) (lf 44535120453701)) (lf 2040055) (lf 7822194192156302082076)) (node (node (lf 1035927981061849222) (lf 5534653800828964536328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843418185) (lf 7674737332057157451802) (lf 62127843418185) (lf 62127843418185)) (lf 3391773) (lf 126450682888232)))) (node (node (node (node (lf 548875) (lf 1117019159478976552) (lf 548875) (lf 548875)) (node (lf 6862972516324592599178) (lf 909801896485748744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 936849888300892192) (lf 14430150867) (lf 14430150867)) (lf 3440941)) (node (node (lf 7526974222789667537028) (lf 918839889582719040) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 792708308590264328) (lf 12550824083) (lf 12550824083)) (node (lf 14967070927) (lf 127554758230058) (lf 14967070927) (lf 14967070927)) (lf 85770966892555)) (node (node (lf 7896026205551422750854) (lf 1117021363334217792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624713411) (lf 891813890684928012) (lf 13624713411) (lf 13624713411)) (lf 131957033582820) (lf 14630322183)) (node (node (lf 12953329821) (lf 9150666050922397696102) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 127557308121108) (lf 42336231399437) (lf 42336231399437)) (lf 16510599358) (lf 119857237000220))) (node (node (node (lf 1597587) (lf 119858310742060) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 675614718278418440) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 7305658340891777351716) (lf 1761367) (lf 1761367)) (lf 3162439)) (node (node (lf 1695883) (lf 136351925076040) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 882780301137838088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 891817192172601406) (lf 123710025113761) (lf 123710025113761)) (lf 1008892087498440732)) (node (node (lf 120409073901723) (lf 1026943867054456904) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747289283) (lf 999881586956746772) (lf 117111747289283) (lf 117111747289283)) (lf 16175177901) (lf 128657088667732)) (node (node (lf 15235080355) (lf 12349341728) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 7305703369191469744150) (lf 130306155323533) (lf 130306155323533)) (lf 3293449) (lf 1117021360918298652))) (node (node (node (lf 13221798021) (lf 9150666019036560490540) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 7674566185375712411656) (lf 7449600047) (lf 7449600047)) (node (lf 2040021) (lf 7674737337554715590692) (lf 2040021) (lf 2040021)) (lf 3424597)) (node (node (lf 3288604689) (lf 126458468450406) (lf 3288604689) (lf 3288604689)) (node (lf 102816283967642) (lf 999876089398591500) (lf 102816283967642) (lf 102816283967642)) (node (lf 23891583044) (lf 127557308973136) (lf 23891583044) (lf 23891583044)) (lf 94567060275244)) (node (node (lf 121506840682637) (lf 128657491853388) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151028807) (lf 936838887815544852) (lf 56630151028807) (lf 56630151028807)) (lf 132507057660081) (lf 1117019160754192486)) (node (node (lf 25841275035683) (lf 13154844740) (lf 25841275035683) (lf 25841275035683)) (node (lf 7449731143) (lf 1044949472826228758) (lf 7449731143) (lf 7449731143)) (lf 3277077) (lf 15704997928))) (node (node (node (lf 352267) (lf 1053954475205165110) (lf 352267) (lf 352267)) (node (lf 132504104607919) (lf 7305658325498614562824) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305045) (lf 1044942876830105638) (lf 15101305045) (lf 15101305045)) (lf 3309935)) (node (node (lf 10403111059) (lf 119859652919360) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 720652913575460876) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 1044949476315889738) (lf 61029808136231) (lf 61029808136231)) (lf 14631256203)) (node (node (lf 14966595743) (lf 1053968770869805140) (lf 14966595743) (lf 14966595743)) (node (lf 1477224663142154308) (lf 114361557975060) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2023639) (lf 1053942378832248860)) (node (node (lf 22542605918217) (lf 6493884492663606050824) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843385361) (lf 6493992592248802672672) (lf 62127843385361) (lf 62127843385361)) (lf 3277089) (lf 119860458258472)))) (node (node (node (node (lf 1106053) (lf 819749695013699628) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 74774172827656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 1044939577892519968) (lf 14698602707) (lf 14698602707)) (lf 3424567)) (node (node (lf 385035) (lf 128655746875456) (lf 385035) (lf 385035)) (node (lf 1458340) (lf 909828288926007304) (lf 1458340) (lf 1458340)) (node (lf 8265145767599913156766) (lf 936849889374634032) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9060286475)) (node (node (lf 1319049) (lf 1035940071326974024) (lf 1319049) (lf 1319049)) (node (lf 14161600707) (lf 7305793435686459179020) (lf 14161600707) (lf 14161600707)) (lf 129207851638955) (lf 125353386082376)) (node (node (lf 15100813457) (lf 9395404812) (lf 15100813457) (lf 15100813457)) (node (lf 121510062301387) (lf 7305604289999667413014) (lf 121510062301387) (lf 121510062301387)) (lf 3195139) (lf 1053958871506911260))) (node (node (node (lf 1409359877) (lf 1116987273641525292) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 7231817306008113594376) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134471) (lf 7231916400593078714404) (lf 14430134471) (lf 14430134471)) (lf 3293511)) (node (node (lf 1433759) (lf 1026932877709574220) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 909801898902110216) (lf 16711622839) (lf 16711622839)) (node (lf 15101206689) (lf 936856486981271620) (lf 15101206689) (lf 15101206689)) (lf 12483387432)) (node (node (lf 8043618172539944263818) (lf 128658162090056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289221) (lf 891797393312530452) (lf 117111747289221) (lf 117111747289221)) (lf 8855504637150434525356) (lf 1080981567373705302)) (node (node (lf 55528357437477) (lf 10738319392) (lf 55528357437477) (lf 55528357437477)) (node (lf 8117504253868195217548) (lf 891813891356016662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244301) (lf 954857684640038952))) (node (node (node (lf 319495) (lf 119859251167286) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 6125057697579801018376) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350171) (lf 828759099599880230) (lf 122610379350171) (lf 122610379350171)) (lf 3342687)) (node (node (lf 10805715085) (lf 1026943872825852000) (lf 10805715085) (lf 10805715085)) (node (lf 11732417495893667069982) (lf 7231817308207136849932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108474425541) (lf 7674737351848366751806) (lf 128108474425541) (lf 128108474425541)) (lf 963870384875814966)) (node (node (lf 120957017759884) (lf 9150593979034708475980) (lf 120957017759884) (lf 120957017759884)) (node (lf 118211393151171) (lf 891803990382395412) (lf 118211393151171) (lf 118211393151171)) (lf 132506990543024) (lf 102265050693660)) (node (node (lf 56628540153895) (lf 15570862148) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 7231844337501482516506) (lf 14966989007) (lf 14966989007)) (lf 3227927) (lf 918839882200645672))) (node (node (node (lf 1400971) (lf 8855401025763917086774) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 1044926382142177288) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 1044943976341749798) (lf 14832803997) (lf 14832803997)) (lf 3252619)) (node (node (lf 945853788618670227) (lf 1053954475876253760) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1441187619047604256) (lf 6494001588452941152268) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 135805324288199) (lf 126456320581734)) (node (node (lf 12819095703) (lf 128658163056740) (lf 12819095703) (lf 12819095703)) (node (lf 129206375243971) (lf 936856480001851412) (lf 129206375243971) (lf 129206375243971)) (lf 3080313) (lf 119859250954268)) (node (node (lf 1333088032240467976) (lf 7674476113383164837896) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 123709085573325) (lf 6494001599448057430048) (lf 123709085573325) (lf 123709085573325)) (lf 3309861) (lf 1080976068271767592)))) (node (node (node (node (lf 1597573) (lf 864793394579767340) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 6124994647185017716744) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1044942876427452448) (lf 14698569875) (lf 14698569875)) (lf 3326271)) (node (node (lf 81605370723245044590002182) (lf 116560715481160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 170428463505446) (lf 101164197462024) (lf 170428463505446) (lf 170428463505446)) (node (lf 193520556818464) (lf 7453367408067613327408) (lf 193520556818464) (lf 193520556818464)) (lf 123154362793995)) (node (node (lf 1269787) (lf 128657088217160) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8191246158425383026700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1062978719843958954) (lf 136348502523976)) (node (node (lf 2885984291) (lf 108861046964236) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871749) (lf 1044923084546768918) (lf 130305886871749) (lf 130305886871749)) (lf 3350935) (lf 1117012564825276444))) (node (node (node (lf 2483134469) (lf 1026940573351444524) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 6125039683181291503624) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430036119) (lf 882806693040783396) (lf 14430036119) (lf 14430036119)) (lf 3244363)) (node (node (lf 1187857) (lf 119860996030548) (lf 1187857) (lf 1187857)) (node (lf 2039993) (lf 1044957168468213768) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 909835988728627270) (lf 15369789635) (lf 15369789635)) (lf 123154362794024)) (node (node (lf 18143888236565) (lf 1117019159478976584) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 101165807435796) (lf 954875284410613892) (lf 954875284410613892)) (lf 13503521126143398363182) (lf 1035951068658057312)) (node (node (lf 125905692565667) (lf 107763280150566) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 7453367393773962166294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3211535) (lf 128655074705448))) (node (node (node (lf 1368199) (lf 1053947878135300150) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 7453223270889304653832) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253867210) (lf 1044931881713664038) (lf 999920078253867210) (lf 999920078253867210)) (lf 3514795)) (node (node (lf 11879456905) (lf 128658162794596) (lf 11879456905) (lf 11879456905)) (node (lf 12953575607) (lf 6493974566855176880140) (lf 12953575607) (lf 12953575607)) (node (lf 130307766132901) (lf 1044946177378304068) (lf 130307766132901) (lf 130307766132901)) (lf 128655074705419)) (node (node (lf 6375612447) (lf 9150621000632472748108) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 91266847391764) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 1080949679992406044)) (node (node (lf 56628540203047) (lf 15570960464) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 891813891624452122) (lf 1712209) (lf 1712209)) (lf 3162395) (lf 112155286896680))) (node (node (node (lf 80999653353768227677749252) (lf 9150593966940080570422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564880016) (lf 7453250292487068925960) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332690001999) (lf 7305703380186586021930) (lf 53332690001999) (lf 53332690001999)) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 9150548936441364922432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691323553) (lf 1044926382410612748) (lf 106115691323553) (lf 106115691323553)) (lf 1108013067185733798) (lf 136351925231736)) (node (node (lf 35736342749213) (lf 1053968771675111520) (lf 35736342749213) (lf 35736342749213)) (node (lf 129207314800843) (lf 909835981346619412) (lf 129207314800843) (lf 129207314800843)) (lf 16712130793) (lf 1080966175620202524)) (node (node (lf 10994466657705893576714) (lf 675614712372822024) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085556881) (lf 1044926383752790048) (lf 123709085556881) (lf 123709085556881)) (lf 3424553) (lf 1117010363385823272))))) (node (node (node (node (node (lf 286725) (lf 1080987063388209192) (lf 286725) (lf 286725)) (node (lf 129205167038635) (lf 101164196724744) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080978823360118928) (lf 1044931881311010848) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260715)) (node (node (lf 112710479093893) (lf 1117021362663129142) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 7453277314084833198088) (lf 1466515) (lf 1466515)) (node (lf 15101321423) (lf 7674737340853250474026) (lf 15101321423) (lf 15101321423)) (lf 3219847)) (node (node (lf 10256777031044682629126) (lf 1053967670015983680) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4765294659) (lf 8191147079233580695564) (lf 4765294659) (lf 4765294659)) (lf 136905372803301) (lf 112159246352456)) (node (node (lf 10625756967207516209168) (lf 1053968771943546980) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8634058124478159274122) (lf 936859778536783892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577716415) (lf 981890282352541724))) (node (node (node (lf 1335435) (lf 1080966176693944364) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 7453160220494521352200) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916741) (lf 1044949473497317408) (lf 14295916741) (lf 14295916741)) (lf 3506497)) (node (node (lf 1695889) (lf 126456320278600) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 7674728314962298044424) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025212113) (lf 8191246178216592326704) (lf 123710025212113) (lf 123710025212113)) (lf 954848891969896476)) (node (node (lf 102814874558611) (lf 15705260104) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 882787994900283412) (lf 55530505183301) (lf 55530505183301)) (lf 15906726061) (lf 1080976069815566412)) (node (node (lf 15235063971) (lf 12349292570) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 7674593214670058078230) (lf 130306155323589) (lf 130306155323589)) (lf 3211529) (lf 1053968767111708700))) (node (node (node (lf 11074084997) (lf 8855473077860397006892) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 7231844327605877866504) (lf 3154468903) (lf 3154468903)) (node (lf 1843415) (lf 7305793448880598712356) (lf 1843415) (lf 1843415)) (lf 3342673)) (node (node (lf 2214731785) (lf 1117009268303659092) (lf 2214731785) (lf 2214731785)) (node (lf 102816351084699) (lf 891789696731086860) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 936859785516154954) (lf 15772442819) (lf 15772442819)) (lf 136348502523944)) (node (node (lf 1279039888305635340) (lf 1053958874728136780) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 47833655337027) (lf 747687700647411732) (lf 47833655337027) (lf 47833655337027)) (lf 202317723467824) (lf 128658162409572)) (node (node (lf 15369281669) (lf 12349423658) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 8191246163922941165590) (lf 6375989323) (lf 6375989323)) (lf 3178773) (lf 14631256104))) (node (node (node (lf 79174032212100) (lf 1026920777310076982) (lf 79174032212100) (lf 79174032212100)) (node (lf 91882494649641645491191824) (lf 828753600028393480) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853205) (lf 7305793449980110340134) (lf 14832853205) (lf 14832853205)) (lf 3211631)) (node (node (lf 1543675923) (lf 131957100331120) (lf 1543675923) (lf 1543675923)) (node (lf 12819325087) (lf 7674566187574735667212) (lf 12819325087) (lf 12819325087)) (node (lf 1062975421309026468) (lf 1044949476047454278) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 12483354696)) (node (node (lf 6375858207) (lf 1053965472334872660) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 936845484885409812) (lf 40136939708425) (lf 40136939708425)) (lf 16712130791) (lf 981879287236100124)) (node (node (lf 1035927981531652230) (lf 5682227753418909384712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192781) (lf 8191246166121964421146) (lf 62128917192781) (lf 62128917192781)) (lf 3178785) (lf 15704064040)))) (node (node (node (node (lf 286739) (lf 131957099724840) (lf 286739) (lf 286739)) (node (lf 8633859947400709554314) (lf 936823494652624904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 127555698163744) (lf 14698586323) (lf 14698586323)) (lf 3522861)) (node (node (lf 7527046280383705464964) (lf 119859653853248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606373) (lf 855785093397463048) (lf 12416606373) (lf 12416606373)) (node (lf 14967070879) (lf 855785096081817648) (lf 14967070879) (lf 14967070879)) (lf 9060024331)) (node (node (lf 1319063) (lf 9150666030031676768320) (lf 1319063) (lf 1319063)) (node (lf 14161584323) (lf 936849886958714892) (lf 14161584323) (lf 14161584323)) (lf 136355080093924) (lf 14630322187)) (node (node (lf 15100813469) (lf 9126969352) (lf 15100813469) (lf 15100813469)) (node (lf 44535388872717) (lf 114356591919124) (lf 44535388872717) (lf 44535388872717)) (lf 1818814) (lf 128653330022428))) (node (node (node (lf 1597603) (lf 1008900880974020652) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 5903651732698609958920) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 7674593222366639472676) (lf 52232641372183) (lf 52232641372183)) (lf 3211591)) (node (node (lf 1302663) (lf 954875283671515212) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 1044943974328483848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305041) (lf 936853188446388286) (lf 15101305041) (lf 15101305041)) (lf 1035913685262712860)) (node (node (lf 120409073868947) (lf 128657893621832) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 127553415331860) (lf 125907840311491) (lf 125907840311491)) (lf 15906676941) (lf 1080980467862077524)) (node (node (lf 12013887651) (lf 108862389141536) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 7674638250666331865110) (lf 121509793800333) (lf 121509793800333)) (lf 3326217) (lf 9150666010240467468316))) (node (node (node (lf 1105927) (lf 102266795786294) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 8191075019440519381000) (lf 11879702699) (lf 11879702699)) (node (lf 2040033) (lf 8191246171619522560036) (lf 2040033) (lf 2040033)) (lf 3490133)) (node (node (lf 5436088337) (lf 15705260218) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 7231799293808627335180) (lf 1564735) (lf 1564735)) (node (lf 23891583012) (lf 114361558220880) (lf 23891583012) (lf 23891583012)) (lf 128654403534855)) (node (node (lf 87971467575436) (lf 1080983771027472460) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630687899719) (lf 999889283538255892) (lf 56630687899719) (lf 56630687899719)) (lf 132506789224625) (lf 131957099913328)) (node (node (lf 30239321546787) (lf 13960151120) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449862223) (lf 6051252716781923729434) (lf 7449862223) (lf 7449862223)) (lf 3293461) (lf 131953878499368))) (node (node (node (lf 614411) (lf 9150503894947532996662) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 7453232278088559411208) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305037) (lf 882796793812254758) (lf 15101305037) (lf 15101305037)) (lf 3342703)) (node (node (lf 12013723795) (lf 1035933474257174592) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 6493992581253686394892) (lf 175926223028272) (lf 175926223028272)) (lf 196819964190758) (lf 123157785665632)) (node (node (lf 10671579287) (lf 9150621005030519259220) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 891817184522125332) (lf 1663051) (lf 1663051)) (lf 2023607) (lf 9150404801462079504412)) (node (node (lf 26940786663433) (lf 828739306377019400) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192721) (lf 7010501426313609642016) (lf 62128917192721) (lf 62128917192721)) (lf 3293473) (lf 1008918473160097832)))) (node (node (node (node (lf 1138821) (lf 1053942379905990700) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 5682272789415183171592) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 7305793446681575456800) (lf 14430134467) (lf 14430134467)) (lf 3522871)) (node (node (lf 385055) (lf 1080969476168351808) (lf 385055) (lf 385055)) (node (lf 1507492) (lf 936849886690279432) (lf 1507492) (lf 1507492)) (node (lf 1843297) (lf 127555698294832) (lf 1843297) (lf 1843297)) (lf 112159246352395)) (node (node (lf 1515681) (lf 128656551280712) (lf 1515681) (lf 1515681)) (node (lf 15235342531) (lf 7674728317161321299980) (lf 15235342531) (lf 15235342531)) (lf 129758144512202) (lf 126452897726536)) (node (node (lf 15101075617) (lf 91268860657676) (lf 15101075617) (lf 15101075617)) (node (lf 130306155323595) (lf 7674539171474529533974) (lf 130306155323595) (lf 130306155323595)) (lf 3227907) (lf 9150539909450900865052))) (node (node (node (lf 2483101701) (lf 1053954474534076460) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 7453178234893030866952) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14967038151) (lf 7305703376888051138596) (lf 14967038151) (lf 14967038151)) (lf 3457353)) (node (node (lf 1695903) (lf 128656552181836) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 8191291192222633558024) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976714698912) (lf 999906881764573252) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9060286504)) (node (node (lf 8043618171440365453450) (lf 1080989262411497544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311429) (lf 936833390257324052) (lf 125907840311429) (lf 125907840311429)) (lf 62129856897103) (lf 126458468032614)) (node (node (lf 88255274378863047984037892) (lf 96768163708966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707800064226900869260) (lf 936849887629803542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293453) (lf 119858310512680))) (node (node (node (lf 581639) (lf 1026922981836488758) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 6493992579054663139336) (lf 12819226795) (lf 12819226795)) (node (lf 121510733373595) (lf 7231916401692590342182) (lf 121510733373595) (lf 121510733373595)) (lf 3408225)) (node (node (lf 11879456909) (lf 128657894359136) (lf 11879456909) (lf 11879456909)) (node (lf 1432179870104141854) (lf 7305604284502109274124) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 128108474425509) (lf 1044943977952362558) (lf 128108474425509) (lf 128108474425509)) (lf 1008906381149601846)) (node (node (lf 2214846491) (lf 1053967670821290060) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 936839987327189012) (lf 127008023044291) (lf 127008023044291)) (lf 2023651) (lf 864776894657396764)) (node (node (lf 30239724199971) (lf 114362497499206) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 7305631313796454940698) (lf 13893198023) (lf 13893198023)) (lf 3277079) (lf 119859652853800))) (node (node (node (lf 1663115) (lf 128657491673142) (lf 1663115) (lf 1663115)) (node (lf 1080969475564880044) (lf 747672312316477448) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832738461) (lf 7674755353052736733222) (lf 14832738461) (lf 14832738461)) (lf 3375481)) (node (node (lf 46731190509587) (lf 9150503900445091135552) (lf 46731190509587) (lf 46731190509587)) (node (lf 175926222913568) (lf 7231871351402665394188) (lf 175926222913568) (lf 175926222913568)) (lf 128108608413863) (lf 15704997895)) (node (node (lf 14966579351) (lf 131957100593264) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 999906875724562452) (lf 129207314784459) (lf 129207314784459)) (lf 3080313) (lf 1008908581582143516)) (node (node (lf 1333091880732491784) (lf 8190984947447971807240) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 132505178595533) (lf 7231871362397781671968) (lf 132505178595533) (lf 132505178595533)) (lf 3162407) (lf 1117004865827602472)))) (node (node (node (node (lf 1204359) (lf 102266124697644) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458404) (lf 6493929528659879837704) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8043744303020015894674) (lf 882793495277371424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3350935)) (node (node (lf 1187979) (lf 117660227125320) (lf 1187979) (lf 1187979)) (node (lf 170428463505430) (lf 7231979435594699227144) (lf 170428463505430) (lf 170428463505430)) (node (lf 1585320401457250336) (lf 7674728336952530599984) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 131950455947275)) (node (node (lf 10404098780955983101962) (lf 1117009263874179144) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1613893) (lf 1044943974596919308) (lf 1613893) (lf 1613893)) (lf 129207784521898) (lf 954875280248963148)) (node (node (lf 2886000675) (lf 15570403340) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 7305649325995941199894) (lf 112713566560397) (lf 112713566560397)) (lf 3482023) (lf 1053965468576776220))) (node (node (node (lf 4630618117) (lf 128657491591212) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 6272613635771236352008) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631495) (lf 891813892295540772) (lf 122609976631495) (lf 122609976631495)) (lf 3293515)) (node (node (lf 1140957193) (lf 1026937275756085332) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 127552476528648) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 936857586492899398) (lf 15369789603) (lf 15369789603)) (lf 125353386082344)) (node (node (lf 18143888236557) (lf 131957099724872) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 882793492458504212) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1974385) (lf 1080987064931844192)) (node (node (lf 15369281699) (lf 108862791794726) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 7674728322658879438870) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 105565599039528))) (node (node (node (lf 1630343) (lf 8855301946572114755638) (lf 1630343) (lf 1630343)) (node (lf 62125695672361) (lf 7674584199774221926408) (lf 62125695672361) (lf 62125695672361)) (node (lf 999920078253867162) (lf 882806693175001126) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391845)) (node (node (lf 14026940553) (lf 1080989267377651812) (lf 14026940553) (lf 14026940553)) (node (lf 12953575599) (lf 828750301761896460) (lf 12953575599) (lf 12953575599)) (node (lf 128108474179749) (lf 8191291225207982391364) (lf 128108474179749) (lf 128108474179749)) (lf 128655075401782)) (node (node (lf 2080595991) (lf 1080992567120494668) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 891806189405683732) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1859763) (lf 1116978477548240924)) (node (node (lf 88858040197222780681601030) (lf 15571075166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412361) (lf 936849887898239002) (lf 53331750412361) (lf 53331750412361)) (lf 3195163) (lf 116553870278696))) (node (node (node (lf 81000833945388945089052676) (lf 1053967669344895030) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564863632) (lf 7674611221371986198536) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12913153249393488019486) (lf 891813892698193962) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473785)) (node (node (lf 1243039678052057092) (lf 1026940574693621824) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288670369) (lf 828759097855049740) (lf 106115288670369) (lf 106115288670369)) (lf 1108012517094375590) (lf 105562176553024)) (node (node (lf 53330676293661) (lf 9150621011627589025888) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 936857579513495572) (lf 129207314768067) (lf 129207314768067)) (lf 16712016057) (lf 1116994972639232028)) (node (node (lf 1342097980609806346) (lf 693629111150739464) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132505178579089) (lf 1044928582776078368) (lf 132505178579089) (lf 132505178579089)) (lf 3457321) (lf 125358956118056))))) (node (node (node (node (node (lf 155659) (lf 1117015860944044072) (lf 155659) (lf 155659)) (node (lf 129205167055019) (lf 882780298318872584) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069898670224) (lf 882806692772347936) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3309867)) (node (node (lf 112711552966797) (lf 9150666024534118629430) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 7674638242969750470664) (lf 12550856883) (lf 12550856883)) (node (lf 15101321375) (lf 891806192090267690) (lf 15101321375) (lf 15101321375)) (lf 3416479)) (node (node (lf 10256777044239291965446) (lf 9150620994035402981440) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5033746499) (lf 1044931879968833548) (lf 5033746499) (lf 5033746499)) (lf 1117024664621465828) (lf 116557292929096)) (node (node (lf 10805829789) (lf 1080992568731107428) (lf 10805829789) (lf 10805829789)) (node (lf 1679437) (lf 999910174259494932) (lf 1679437) (lf 1679437)) (lf 2015454) (lf 1053947876390469660))) (node (node (node (lf 1597579) (lf 1053947877464211500) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 7674521149379438624776) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832804037) (lf 6494001601647080685604) (lf 14832804037) (lf 14832804037)) (lf 3522881)) (node (node (lf 1302667) (lf 15704997960) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 8191237149027105013768) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321425) (lf 1044943977012838448) (lf 15101321425) (lf 15101321425)) (lf 963856091224653852)) (node (node (lf 120407060603027) (lf 131956025983048) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 891795194289242132) (lf 55531042054213) (lf 55531042054213)) (lf 16175177957) (lf 1026937272333533268)) (node (node (lf 11476983971) (lf 91270202834976) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 828759098526138390) (lf 114912724033677) (lf 114912724033677)) (lf 3227913) (lf 9150620974244193681436))) (node (node (node (lf 11074117765) (lf 9150620983040286703660) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 7305631303900850290696) (lf 4228243495) (lf 4228243495)) (node (lf 2040023) (lf 7674728330355460833316) (lf 2040023) (lf 2040023)) (lf 3375445)) (node (node (lf 3288473609) (lf 123159933567072) (lf 3288473609) (lf 3288473609)) (node (lf 104466155454634) (lf 909804095509004300) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772442787) (lf 127556906319946) (lf 15772442787) (lf 15772442787)) (lf 136348770959400)) (node (node (lf 88521223397517) (lf 9150539935839179931724) (lf 88521223397517) (lf 88521223397517)) (node (lf 56629748359235) (lf 792723697592205332) (lf 56629748359235) (lf 56629748359235)) (lf 132507057856721) (lf 128658296627302)) (node (node (lf 1026915284114751620) (lf 12349472816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1044943975268007958) (lf 7449731147) (lf 7449731147)) (lf 3195157) (lf 123157785346088))) (node (node (node (lf 106507) (lf 128655074852918) (lf 106507) (lf 106507)) (node (lf 91882494649641645491159056) (lf 7010510420318724866056) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832853197) (lf 7674728331454972461094) (lf 14832853197) (lf 14832853197)) (lf 3244399)) (node (node (lf 1812111379) (lf 136355146842232) (lf 1812111379) (lf 1812111379)) (node (lf 7084410014100092207262) (lf 8191075021639542636556) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1062977070777794724) (lf 936857581526843462) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 12483387464)) (node (node (lf 10805829787) (lf 1053967671358160980) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 127555160375316) (lf 44535120453641) (lf 44535120453641)) (lf 16712130743) (lf 1053936881274028060)) (node (node (lf 8486322024707295297670) (lf 5903588682303826657288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 6125057710773940551712) (lf 62128917192777) (lf 62128917192777)) (lf 3211553) (lf 136347495497768)))) (node (node (node (node (lf 548883) (lf 136355146301480) (lf 548883) (lf 548883)) (node (lf 8633913991695816810634) (lf 999873890375335944) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 101165808074784) (lf 14295916739) (lf 14295916739)) (lf 3309873)) (node (node (lf 7527046286980775231620) (lf 1008911882130292800) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349489316) (lf 882806691161735176) (lf 12349489316) (lf 12349489316)) (node (lf 14967038159) (lf 882806693846089776) (lf 14967038159) (lf 14967038159)) (lf 100064618266635)) (node (node (lf 1237129) (lf 119860458258504) (lf 1237129) (lf 1237129)) (node (lf 15235326147) (lf 127555697999884) (lf 15235326147) (lf 15235326147)) (lf 136355549880550) (lf 14630871112)) (node (node (lf 106113677893777) (lf 108860778528776) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495239061920104460) (lf 127558247759892) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16510599358) (lf 1116978477548503068))) (node (node (node (lf 7158066364012550996100) (lf 1035922479140896812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 6125012661583527231496) (lf 130304007577765) (lf 130304007577765)) (node (lf 188022797295686) (lf 1044926384021225508) (lf 188022797295686) (lf 188022797295686)) (lf 3227975)) (node (node (lf 1433735) (lf 119860459159628) (lf 1433735) (lf 1433735)) (node (lf 9076653868811560468630) (lf 7674755336560062316552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304993) (lf 127556101013566) (lf 15101304993) (lf 15101304993)) (lf 1116978478555529244)) (node (node (lf 6862900449933387776138) (lf 1117015860944044104) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182403) (lf 747682203089190932) (lf 125908377182403) (lf 125908377182403)) (lf 15906676909) (lf 119861129830486)) (node (node (lf 15235113123) (lf 114359947362336) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 1044931880639922198) (lf 130305886822541) (lf 130305886822541)) (lf 3178765) (lf 102266124468264))) (node (node (node (lf 73735) (lf 918836590779400246) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 1044923083607244808) (lf 11879702695) (lf 11879702695)) (node (lf 136354475983060) (lf 1044943976207532068) (lf 136354475983060) (lf 136354475983060)) (lf 3359063)) (node (node (lf 5436219409) (lf 131956026589296) (lf 5436219409) (lf 5436219409)) (node (lf 35738356211759) (lf 7674521151578461880332) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848296484) (lf 7305793463174249873470) (lf 195719848296484) (lf 195719848296484)) (lf 102266796335158)) (node (node (lf 120957017759898) (lf 8412724216084984234060) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217785703672605851654) (lf 792724797103849492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132506990739664) (lf 1117024658043895920)) (node (node (lf 30239724216359) (lf 1900728) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448523) (lf 6125039693076896153626) (lf 14027448523) (lf 14027448523)) (lf 3162391) (lf 136351925076008))) (node (node (node (lf 1155211) (lf 1053958873251741750) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 7674593206973476683784) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101304989) (lf 7674737338654227218470) (lf 15101304989) (lf 15101304989)) (lf 3457393)) (node (node (lf 12013756563) (lf 128655745941568) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 7305649320498383061004) (lf 175926223028256) (lf 175926223028256)) (lf 196819494158374) (lf 123157785698400)) (node (node (lf 12819095707) (lf 1080992567657365588) (lf 12819095707) (lf 12819095707)) (node (lf 12175202411205714526218) (lf 891820483057057812) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16577781975) (lf 102265050955804)) (node (node (lf 26940786647049) (lf 7231754255613330292744) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553310987325458780586000) (lf 7305649331493499338784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195173) (lf 1026932871938015272)))) (node (node (node (node (lf 1204357) (lf 8855256905078282829868) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 5903633718300100444168) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 7674728328156437577760) (lf 14430134419) (lf 14430134419)) (lf 3277119)) (node (node (lf 647199) (lf 1116998273187381312) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 999900281473581064) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 7305766433879904206896) (lf 53332689952801) (lf 53332689952801)) (lf 117656804573195)) (node (node (lf 1515657) (lf 1117004865827602504) (lf 1515657) (lf 1515657)) (node (lf 14161633475) (lf 1044942875085275148) (lf 14161633475) (lf 14161633475)) (lf 129758144512170) (lf 15704580168)) (node (node (lf 8265006124671624773776) (lf 96766418878476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082829) (lf 7231844335302459260950) (lf 114912724082829) (lf 114912724082829)) (lf 3260675) (lf 1026940572277702684))) (node (node (node (lf 4630585349) (lf 1053958872580653100) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 7674539163777948139528) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16577716439) (lf 7674638258362913259556) (lf 16577716439) (lf 16577716439)) (lf 3162443)) (node (node (lf 1695919) (lf 1080976073238118476) (lf 1695919) (lf 1695919)) (node (lf 1581241) (lf 1044949471886704648) (lf 1581241) (lf 1581241)) (node (lf 15504023779) (lf 127556503666756) (lf 15504023779) (lf 15504023779)) (lf 116557292929064)) (node (node (lf 8043618172539877081226) (lf 1117018059967332424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182341) (lf 999883785980035092) (lf 125908377182341) (lf 125908377182341)) (lf 13503521126143398363182) (lf 15705260167)) (node (node (lf 10773348921001831055364) (lf 12349390886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898132620) (lf 127555698081814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3326221) (lf 128654403534888))) (node (node (node (lf 1122439) (lf 128655344189494) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 828752500516749320) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 7305703377987562766374) (lf 122610245066955) (lf 122610245066955)) (lf 3440993)) (node (node (lf 14026940557) (lf 1080987068354396256) (lf 14026940557) (lf 14026940557)) (node (lf 1432179319744348190) (lf 6051252709085342334988) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 125909316706469) (lf 8191246189211708604484) (lf 125909316706469) (lf 125909316706469)) (lf 128655074705415)) (node (node (lf 2214846487) (lf 9150611993433217990732) (lf 2214846487) (lf 2214846487)) (node (lf 127008023109831) (lf 999890383049900052) (lf 127008023109831) (lf 127008023109831)) (lf 2023635) (lf 119857236738076)) (node (node (lf 56628003266595) (lf 15570878534) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966972619) (lf 1044923084815204378) (lf 14966972619) (lf 14966972619)) (lf 3293463) (lf 128655745876008))) (node (node (node (lf 1155085) (lf 1117012566570106934) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 6494019600652427411464) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8265136760400524181660) (lf 1044946175365038118) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3408249)) (node (node (lf 46731190509573) (lf 1053958873922830400) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691389105) (lf 7305658327697637818380) (lf 106115691389105) (lf 106115691389105)) (lf 1108013067185963206) (lf 15704998027)) (node (node (lf 14966841503) (lf 136355147104376) (lf 14966841503) (lf 14966841503)) (node (lf 120410416439491) (lf 127556502716436) (lf 120410416439491) (lf 120410416439491)) (lf 3080313) (lf 1026922980091658268)) (node (node (lf 1400875) (lf 1044912088490803208) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 7305658338692754096160) (lf 132506252353743) (lf 132506252353743)) (lf 3227943) (lf 1026937269984591912)))) (node (node (node (node (lf 1335431) (lf 119859251085356) (lf 1335431) (lf 1335431)) (node (lf 1351106279510458380) (lf 828744803935240200) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1744981) (lf 8191246169420499304480) (lf 1744981) (lf 1744981)) (lf 3408193)) (node (node (lf 1187975) (lf 14631256136) (lf 1187975) (lf 1187975)) (node (lf 1396149973036613654) (lf 7453340364479616499720) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1585320401457250336) (lf 8191237171017337569328) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770966990876)) (node (node (lf 1270031589404983306) (lf 123159932829768) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 46734143692867) (lf 1044949472155140108) (lf 46734143692867) (lf 46734143692867)) (lf 16175177963) (lf 1008918475777507404)) (node (node (lf 11208532131) (lf 12349259798) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849485) (lf 7674584207470803320854) (lf 121509793849485) (lf 121509793849485)) (lf 3514795) (lf 9150593952646429409308))) (node (node (node (lf 2483200005) (lf 1053965469650518060) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 6493974564656153624584) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 936849888569327652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342667)) (node (node (lf 2214731789) (lf 1035944475010842708) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276715) (lf 747674506507747340) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772475619) (lf 999907981276201030) (lf 15772475619) (lf 15772475619)) (lf 126452897726504)) (node (node (lf 15944730714125) (lf 136355146301512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 891800691847462932) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856716849) (lf 1117015861950873696)) (node (node (lf 11611185285) (lf 114360350015526) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 8191237156723686408214) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 12482838568))) (node (node (node (lf 40134925950981) (lf 9150449851752004452406) (lf 40134925950981) (lf 40134925950981)) (node (lf 62126769446957) (lf 1044925282630533128) (lf 62126769446957) (lf 62126769446957)) (node (lf 999920078253801626) (lf 891813892429758502) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506533)) (node (node (lf 11879587985) (lf 1117018064396681316) (lf 11879587985) (lf 11879587985)) (node (lf 12953575583) (lf 7231844329804901122060) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 1044949475913236548) (lf 130307497435301) (lf 130307497435301)) (lf 1080963975187660854)) (node (node (lf 4228112411) (lf 1053959974776651860) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865442438) (lf 882802288551657492) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1728691) (lf 774704902646890524)) (node (node (lf 88859811084653856798556166) (lf 1900654) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 7305793443383040573466) (lf 62128917192783) (lf 62128917192783)) (lf 3244315) (lf 14630322216))) (node (node (node (lf 81000834017446539126980612) (lf 1053968768856539190) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 828759097586614280) (lf 1499315) (lf 1499315)) (node (lf 12913153249393488019486) (lf 936849888971980842) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506553)) (node (node (lf 1243039678521843716) (lf 128657491755072) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 106115624272048) (lf 7231916387398939181068) (lf 106115624272048) (lf 106115624272048)) (lf 132506789404901) (lf 1008911878707740736)) (node (node (lf 10625612834976808796176) (lf 1080992568462671968) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 999907975236206612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 136905708339384) (lf 864776895194464284)) (node (node (lf 129204361732267) (lf 720650709317615624) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353681) (lf 828759099197227040) (lf 132506252353681) (lf 132506252353681)) (lf 3162411) (lf 15705260072))))))
set_option maxRecDepth 524288 in
private def p22451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35d40c04db59b6a03e26dfc28d0ac112c66dd84b09b7b0f4420144b181a612c26ddc5470b0536e611985829b6f00b419e4db58b9e17126d9c65b1ab5354e6a981809b1704146c5811c9b630a041654daf842a02326d6c3ab011936ae2b585869b53148c2c14da78a5a340a6cfc4dd067d364e07481550b5e176c08e4d918b6635fe2e480f89adf13746b6c309067d35ae23681969a9f0c3c18685609a9b011c11983af01191a1e10a80888d0b15ac24185868d07038420144b1880e12c420242a98552156415646338c660d3a04dc0cf013519ee0338d6c8ce7014c6a74671817e35ba336c1571a9919ae1e28d6a8cd3055c6cf466382ae3642330c0671b250186027806080c7013c03141dd80a6077203fc06700fd0476034811c823f01a408f434f80aa0d3a03dc06700f50d4602a835083bf014c0ef410580a20412083c051020d040e028810286df01b41b7407d80ce01f2309c67b0c2517ee33d85fa8c831a1c32046098d0e18222f1c6870bc5165633985948be319cc2f845c98ce6172232dc6831afd164634185908c6f1a0c33146298d0618da313c6290c4d1836314860c8cb3196c32c464d8cb61932329c6710cc118d633886348c3b187433646518c3a194a322c61d0c8917ce328866a8bdf19442f945eb8cd217aa2c9c6850b25165e34285ee8023165c00845958b2a00422c9c593002116462c880109a5b01cc6964d1581c234521bfc07506fd023e037808e811b01bc04641e180b607821c0c0750701079e02d81e683c7016c0f141e580b60792109c0730425082e039820a841b01cc106420f80e6083a680c0731a010846039821086b701741ad410b80b2042a045c06f01150226037808899f301c467c413180e204c2097c071025d04d6038813486bb01741ae435f80ba0d7a1acc05d06b1346e1888d1a80cb01140324da581ba359a679c05b19e5368e262802e9ae7031c6b944b1875612c2321c52d0b05185e02180d11a1d16e626e833c8137026c1df84970b721a0c2f286430306097c1f841fd80d207f22f0c13901f10b5e30b82d686c301741b041fd823e17840fe46058a4a08da2f0c6050bc1186632886189b43155c2c5463f8c3a18fa2edc6830bb5367e07281029b3b0f6427e409b819e0efc04d45bf8b7e026a6cdc0e31b330f4c05c4d6d9ada01fa2e5c6690b9518ae31585a29b2f0e1c20246398d0a18e21c1c075070509be13780b89ac3026c6b08104870b01d41c24005853200126cac4c9038d364e018807e8c07169c30145c38b86026a6c8c04f0209363e19684e49aff16e404d4d4f9a9e077a30bc617013517e66bf85f89ad3153413d4d55809e07ac01a8060800b013c6b486510bf2077400680051aa935a602785ab0bae35a230bc5bf0cd2185a6c6c54d04ed362e2e985de9abb004404d8d5d0b25181e32886069adb35b404d45bb8b76026a2e3c5c701f136266bd82f49b0f169c2d9466f80b619ba0fcc06b03f1361612d82f49b07013c062815702fe040c2e985e88c0b19a43024d818c0e35fe32885b49afb035411682729ae301bc06a822d1ae135ee32486208b37166c3224d7983620a4a2fec6710bf935de086843e8b3f167c326466f849e19ba33cc26105d9192633d86788b83170404d46018d0e19222e3c5c70d0a16920fdc1fb0136357430045ff8d0617fa2fbc6730bed35d62f485a78ce6169a6b9c05303da00cc03045b18d0a16c26b8c047011135be0aa813d013601f46b6c5b90d0616ba2cdc09b0b36170a2dec5bd013518be339862e8c6717e432886329ad70c1c21683509ad3018400181029acf01146874d6580ea0f3c05c4d639ac2026a307c60f0135174e33985d29ac3174c33985bc8c1f16fc27981028b33166430745cf8d06173a6a6c051006a0314030809b1a9a168a6afc6690bc117d634185f48bbb1a142ee462b8d0618aa6aec6850b75356e2f281809ab3032c0bf809b1a9a1792099c0710265355e05082729aab040c03085cf0d06168a6a9c0f90bce354634285c69a9f17e404d85990b8104de03880eb026d353634185b89a97016c12b866f833e07822cec59d0cdd185603881368b43168430a41ab835206ac2b0459f8b3e19fa6a4c0e1032d351e1a6842e9a8b09fc1484d438cb2167c31282ee9a83126c69fc6570c96108a344c1a1008e071a308c6890c2134f61408d3b85760a4269cc2b7052134de14082909a6b119c2c14d3383a60a6a698c3fd0aa5192e33d864a9a5f158c2c446478c8e193e344864e84d709c413580b89a5b09541054d2b88e214b419883b09a5315cc24c84098cf219ec32b4401880202942044d27802e00ac19d41a3834606841654d2585920b2c691c073034209541064d0b8622342a690c07507aa0c441c245d58c6213ce33485d489e313c427985609a3f0a041474d1d815602c401741a5834606942b04d1b80ba0f541ac4d1982d6124a68bc5310b0534562558d1387a6101a688c0b3032d019602b80db00c9343e02b80649a1b158c2b485069a1701d41ea837e896312c42c14d09894a160a683c1c5037a00ba682c5311a0711d42c14d01834e082a2bac575099a33fe33b865d8d0e197267ec53119f711b42c14cf981e204c267bc40f082200ba67ac25f0a8933ce0d3825303cd33b61f08cec843b097c10e4cf183a607c2677c3e307ce254a676c34d06d5) (ReplayFast.packedGroup 6 0xe4c22a837e85a705641694673847e19ca6c5c46902a535ee0cc8cb98492077a646cc0503da2fea613c39d174f0c2c1bf49c581be0bec2548196934b15b42c4499f848603042de474b8356078231ec36f0a6e17cc31e474780d601a453e82c3146d1d0e20a83190ac11bee0ae80e90276362a37ccd7b0af11bde72186768de715a42c346f188de12d2377c2b11a891bae2b682db0b151ba6209845b062210fa370c32509951b3e0b48e648d93138c270804b1c8d1b1e14282928d8306cc12d82228093012404746b399722a6c1b28cc28473008c5e882b7004608e4359856304711ace74e850b0afd08e60118e9d04722f442844239804601d403986c704721acc360423980461b242b986770cba1d1c03a806f00e6370c2928743047206c426646c980460adc054802503c21b2403a80730d661b72363c0a9004a078415b874b0dc21b1c364c1d318c51ace292851883fb008c15b8295036207040fe8e950dd507f60118e9d0df21bc4055809d004e005437485750df6113437786e7067e101c1f3832713a1008e37986fb056e1b3c01186b3059a15cc03980710cea18444e2899f134a0a6c122819d02ba03a40fe46b38dee1be415b86cf0d92008c054809d004a1acc12e81e104ee2e9c629829919191bde59d86f6893b11e424e46f38d921b3c15b8015004a3ab422685630afe3aec3798ebd1d761bcc03a8073184e370c37b4c278de21be436480a9013a005401286b304ee071c12e81b303a6309a75ec5050de2071c35981b303a630a275dc6ef0d9202ac054809d002a009428185010d661b9c37c8277080e1bc40e3825d03660f9c61b4eb9832a0c0275bc5690b113ad60bc814c9d6711e42c34eb1860e3572757c4930b0d3ab6054802503c13aae2af82909d5301bc03881509d2f11b474b4ea7832a0c0a59dc51f16753a9619484ca9d47149c2c14ea18652108274fc4bf0a393a5e2948e9697a301bc039852f17a13a76037807304da393274dc581046d3a66037807108e605422e0c53b0be6170274bc07500de0fe41db4e9580ea01c42328e93881a1182748c5250b053936295823697a3070411c4b3b80ea01cc28c47f785da1a8670686208b430c1c730429d853a15cc2d08680890701941814101880e0eda011c0230d4201bc038810d0299008e3678023014e042c08081110906111c37d810d0ae619d43088e4d05391b8e32e84cc89071b8c01180a7021602a417387f70272029c011810b01520b9c04e8483032d1fde3fb806f09061bbc0be8add027e2cea3fbc07117a205f424186ee8fd3012404647dd8fee1fa419287dc9d1f06b40d785609d1b01ac11e85c09d17014c0cc85909d13037c17e82729d0f0f1c18384eb06a13a1607480509d07119c7274e8180da0f1432d4e7f8182032c4f34e7d81aa089c0464e7b82de0b0c0974e7981be39de0b580b89ceb09341128e738342082a67fc4d119fe15ca716c4131c5937160258dc48e43399405c807105951c167398705064e1c82739c32906461c4a738c5431cdf167433e4e6d8a3a148c1bf4b5b847e090c5ad4d81833a01ec6c081f89cd70574074811c9cd309441734e6784a209ca6eccd8700f512ae05e80311ba612ac20181391bb1399603982550171398e234815081df03bc16084890c2939862c985a49ac30a04173405180a23582301c60303f1397e0ce81f89cbb012c0174e5b82da03ac08543d587b20d7a188c3d5062139665958435164d358e0ab8d63020d395e0b782c304aa0b9a72ac2c31a5934fe69f849884fb0354046427584fa028c13a4e5388ea021c0a94e5188d6160a727c41308b9393616683008687147c2c1431186220d6a19cc33900360d0a725c0d701193926024839d1c8f0c2c19d4e458aba1392721c65d0995390620684289c7f07041494e3d85020a4a71dc2b7052938e60948150861b156c27184e100960c3419d4e378662139271ac205059538ce25c85149c63119c1ba845a9c5f11a4716c12908b9102620485729c5712f40174e29897a12ec0174e2788420c740a983bb02f20f6c2504e25881a116a711c4630b0536a62368da884df09a41374d7b9af60bba710c5210b05387e24085869c3b081428b4e1b85b2162270cc281058d385e13685529c2b06841064e138b0a0b22708c06900ce383e0be81449c1b19242b94e0b87a60ffc05c40098b7a00240ef4e0980da0f1c32d4e0788ce11826e3c17f1b8e01ea6e9c0e11ba536660b580e11b3138160a0807a85a7090417582d29c0712fc28a4e0188de054a1a7c03706ca0d3c31580629bff094417b8d689bfb010c0454dfb82da03ac0974df98a620ee26fbc56b0b1137d60778281025d37ce0b08299020537c621c810a9bdf071c1418290807b030c01e838d00fd370e2908dc2826704bc09980f108b5368e2638da29bdb11cc2c14deb8ada161a189c315062615820a5c3a90296022a6f4c3d106b536b61188dac9bcf09fc1474d6981c635a26f2c3ab1bb5120e2b584830b15378e291851a9bc3148c6814d5b8b9e356a6efc4b909c1377628f851895670f2c5594ddb8752160a6ecc38700f9375e2a585829bab08bc2c14dd38956065a6e8c17705cd373e23885829aff14a42c145df9afe177a6e6c25102ee366a6e5c5291a0537260c0807d1b8f16c42f34dc59a9e0cfa6e1c4b90a3537062e485b29aeb)) (q (ReplayFast.packedGroup 6 0x11c439682ad06c60d9c2218749016202b402b8aa7085210342494673833219ca3a4c3310a211cb615683e700221d3c2bc86770c021cb402d805d08861ccc1a6874909f715a427d472d86c60f9c34cc4210e5900461f080110d311cd62c187238042004c294852706791a6602b805b06ce29cc1ed81db157a153c27585290e45076e2b48ec880230d8c1b383dd07d20f9c15680b1015a015c00e8011151e2a9c0ed86950926102c34c8a3302621ac623984288d33015c02c8a2300b629a4026806902ba2aac12484eb0b811a562068465085117ce05880210d29076e02b836300b20d9c511844f022a10ac5228a0702ae039408285d70be6076a160c30706dd076e02b805b14d22aac124819b89d614ea008c36707ba0f841f482ad00b6016402b80210026370476b833b089e10ac0088a65152e287c2b3832109120744518815d1d09004676b82ad089e0fa41ee83670ad610ac0108013067e134c19d8dc100b6016402b81150b0e10c4244856103a2066c0088a0113f627f434c81571d0a075e1248a128337016c02c80571476285c516869902ba3a14049c24914a100460108013067e137427f836707ba0fa402d805900ae004450d8a190d3200fc0cc819b142a039c049824914550746056801d1a0604c20cdc0ad00b2015c00e815502b2285451082c10c29024e02685bb0b260d1c39a401180b6015c02680e502ae04142e98735068e074452980110b7a019c03689e91c9229b2008c03f02ae039408284f3015a016c02b804d003a024c008819b14c21bec51782c50c290746072810509e61a64028824700ae01341a381db03a2075c00886b1007e0a8452c4edb88ca160a76cc04d0532091c3478d629daf37047564ed58532183a75ecdf513fe278409e89fc9beb37d44f3813f145937d60a0813b13c9370601080130a52136419e46a380fa370407d46958a52147c1c0456780ae019c036869513da0e74549438b80a2110c34b432184922a6a156c2ad06421a8c2be838b1bea112c2b34ead884e160a2b3c0af013e017402d80570042004c7568a9118be32c419f85050ace09ec7604ead815e027c02d80570042004c1b3836314ca2a3c19f85050ace137413d8ebc9beb15f402e80570042004c22584470e623ab428185051be93ab635d86ff015e027c02e80570e7a09ec1308a7f06ce32426fac73b067e0d346a0ccb115210e2e1c586d10d4615f402d86b51a82140c38a8d4783a626da6a0c3210d461ad42be86fd015e027c13d871904c2271a3a6c05715311d0602b8a108e0f016402b8a288d470aec39446478a52148c3a643218572112c1908728874309b4181432186420ab401080130742281c19f85010a0a111c35183e70c8e1cb2351c05d0e621cec1a68b688c8f1d243998d470c8e108a1d0c32100b2015c3888707023205e46a04321874200cc02b80590232062c0bc82ad019201740268021002637d43a08501067e32c434987110e0e018c35186b50e26169407a849b071619543688e43039a0c842c94741874237d4156805d0042004c75686df067e32c43a04df580b626da674c1570cb50e8615680b1015a016402b8021002633a438384470232062c351838b1a760a542af8df51daa1b7c19f8a97151e28c42498705027e381c23389ed0742160a76ac0b1015a027c02d8057002629c45178493027e27a4045808908ce36e2674c2ad00b6015c010801319d22994547833f1d5a1b7a674c2ad00ba015c1b18a90940f0174503836706d22dba503c05d00ae28241b18a0699630d9c1b48cb08dbf1b7c2b386ba9577017402b8ce906ce2aea62bc2b90e53158c2bf46c38a5e160a2b3c5050d6a0f9c361438b8ace0acc1c546df8a0214143948ed507ce1b7c0e98748869f0c141a74c2b80ba016c02b8a6b185607bc62b4c2d80b6015c5378c2d03de3162394c5010e513b5636a81d30e753b4e058809f080634d4768c0b1013e101c29484029d9f07a45444ecd88d204a40a74ecb80ae293a764c05d00b613ea763c3a30b053b162398475067532366468a4e9d87089413942af88d2160a143c05b00b20b8414382ae9d7f016c02b8ab718f207ac6284ebd94ae07a453f4ebb80b6015c5328c5303de30a2618c1ed03d630c23a0c6b50e531b440e987148d7b14bc0e08e45051d0e2e02d805904fe0aaa156c5630896111c15d8587016202b42498563013e017401080130afe3af41568407197a0e2c35e833f1d761ae41a686b48d7b015c54a805d197a32cc1b286b48717015c54a805d197a01645da80af013e0134010801303da07ac6498c3f04ee08941168215045e31fc5868583048a00c405e846708a2114c19d8cc517ba32cc1e1838b02ba19ea156c0b1015a124c75e85630afe027c02e80570042004c00f85030a0a0cfc35e8729038e14ac2c1846908ce1144201808b198a32f454a8cb3161a0f0c18382ad017a0d3a394c02100260cfc02b8ec3055a1c543948741064e2a3c0f58c3a855b0084009833f03a63afc1564ec380ba015c54881eb18793afe2758ec2855b016c02c8ebf055a1b42761c05d00ae1aca35ec02100260cfc02e86b90d6a1adc35f86bd069a0c9c6584ec180ba015c54881ed19213afe38a81d30da20b843724ebd8ac615fc058809f00b6318420384030a8e34d275dc5010d7d3ab602d805905b60aa2723c0b10042) (q (ReplayFast.packedGroup 6 0x15cc33a864f085d18fe5ad8a06893f01742128b7f094e002c212849f00ae0174504805b16a602c404f84070a9a2cac5b044258162027c31f836706ca10945c58b77171e129c55d44258c7e0d9400584250c7a283a595c1ed0d75283e1b2836716e60084009801f141e2d2c2db84dd038e109c68b833c941f016c5aa863b83d61aea212c63f06ca0d9c02d8021002610942538b5516e612a45a080c5089216dc19f8b4b05431324150442580b601640268b8916ae2cac5ba84b3095a2d0c0628b5b070e0e941c88a0f170e2cdc1e1830703a2116c1b784250c7616dc2d38d5516992d6e01080131597112419d4a0f81d2055c062838707220e9c5c38acb0786263609e8a528c7f015c4c641d780ae016c0eb8a008c6304544ff43dd8ae6003e33b865d09fa0c7426984cb0e71002e05880ad013e017402d805900ae013424a80ef07ba0ab45068a09140a27ec507840708060e1c08a89ff02ae002c227849308e210342148391074e282c4f0806d07860c1c3a0836f017e153431f8a0316b6170a005c057141a12542158a11000f016402b89fb02ae02c404f840700b6280402e8a09009a15345018a1316b6032c1e584eb000e0d44005800f00a1001e318862f09e616f4003810496bb3b442c14b1b9d9e29ca577cad50b052b86288850f096e139256ac0af013e1524288852f04ed2986058809f1b76101a1eec0ef0162027c1ee8a6106ca2e2c5bb8abb88063b447634a6187ba127e02e8b8087bb03bc15680b1013e01741ee8b7d093e101a362c3971589127e02d805d16a62df42a68b6103da28aa1eec0ef0042004c00f83650c7a2dcc1ee842714c20cf424f8b4b1a2e071a24fc05b16aa016459482ad03d61a3436285790cfe2e3432c83cb049219b424f4a6180b62d5415684dd169607ac515cd290d890f761b2863d16e6016c5aa85b7169607ac1ee463d8162027c2018407138a2de431e8a2116e118f602d8b5109d609241e580b1013e100c1c384070a7a0c1c31e4a21872636ea4e2c3a31b751c9665b836519811ade65e85db86ca32ca150c035054116de01080131b3d0fa66188eba87bb34fc35b411d80ba016c62f8ec10a9a3302077c05d002203bc5b480ef00ba004402b8a91196232fc02c8bb300b6317c1ee83e107d20f9c15680ad0066039408e85a30b4a16ac2e785b11aa216646f98cab0b6e2c2c2ed8119138a051c09c8bdb01f6057420f81050c8f10ac22745db80b201745d9805700b6317c04f804d00263244760823f04c608540468089073a32ec036865b02ba04640a38bda8b6f015c02e8a91006602b400f807d0cc204e40a0813f042a30245ed8e55138a31f410c8c90823b015c02e8a911982016c62f80210026355461e84dd067e0cf43238eac81df004402e805901de28845e240ef81de0ab41f383e907c20044396844f022a0f741ed80b1015a01745158a0716fe2e0459f842709261c9408e800f000603a4599845916f60dbc31d863f0b4e16dc530807d1589047602e8b3f02ae016c5a9804d0042004c00f8a53158a04746aa8a611692017c26e81c70b72394c34f411d82ae016c02e8b53009a168c2ed811d166611645c18b7b04923822530c05b00ba2d4c009801f00c235540f68b4916c2296626e822d038d294e033803100fa16cc2d785a70ba6196c03081cf02051c9602e813914a62b1409e8b3308b21c9432383b694a7027c0098a2f931e022a515c0ef055a0fa41f080110e5a113c20f811506d202b404f805d003a004c01980e51442307c66b8157084a109c3518b1b145604e409d808b17ca0e7422d81309457016c02e8c71006602bc07d85c90b9617a42d4817f1aaa35cc1748c4d1afa3292351c1410d45288607782ad07ce0f8422780b1015a124c206846508521c9450ac6470b05263e1d785828e4b008400984370679135e26b8bd5027e2b8226bc14102762b5221bc5830a5a149c39240ef88561cb41b4801107ba0f841f4805d00b601640108013003e110c077833f140e2ee4632811501ca305433185d109e616c42d48d551ae6311464c84d7038d03be077842b06d2017402d805919ae281c5dc8cd918ca045421b843101ca305433184f30b52355462284d51b7d135e10a822d0cc22c4a077c42b00ba016c02c80ef157631cc5e38b81086e10c408a80e51842198c27985a91aaa313c26b8dbe81df10ac02e805b00b2134c08a80ef174631c45fb8b53086e10c401980e50ac2198c2e88d51131d27f61d68582931f016402e805b17460394056801d050203e409c813b025e2f6215ac46703a103be26e84d30992017402c80ef1cb22e7401982a1833207ac6aa85a50b2e06da083c68d0cb503be08a84c90856017402680ef056a08540838d55189a2fbc5a48437086203946b985610cc630d42e885b10cc20a845778c431c921d240368c48854302bc05682a105ee3582083c05d009a168c2d285cf0b2e0414083800700060034072865b1692073c0da42b5815e027c02e898f0b4635545f78b491ae630d413982b505ee3b64621498f80ba013400f85cf020a041c00380e501d20a6432d8b3316da091472a8b5c81df0454056805d02c205740ab8c1117aa307c21b843101de15823a7c3750a291d2614c82471ac51cb6008869980ae01744c7401187ce0ab41b180110e9e15e433b86010d320f841f380110e4a) (ReplayFast.packedGroup 6 0x1c9a318c1411b9100d605f86a280171384003c55b0851000e02e80570016000c31f80350c6228243a0805900ae04544fd89ff085a001a318c00316e100d601a80030c611c1602e8057148a292c1b18a468d8b017402b8aad15520d8c55b469786c629ba335c9f306c627ba328ca8306c62a1a31fc003006a002c328866b00ae18c42598a4f0afa18fc2c1867188f217c2335c651000600d402e805715222a3c520836309662a522fbc5830162027c1d585f708091946005847902f200d4001863f0b06015c508844d0be111060bc8057009a11042e18e7f017e27aa220c23f088111fe1e4815b092a11fa321c0b1013e101429387048c7f12b4318463d80b2015c5118363144d18c602b8a07141917c62c085f1096911061228a76806f016402b8a2306c6289c51484ad0afa0f12001c05d00b6000c01b8b52878b17c42c14037878a18c401b809b895a160a01bc003006e110402e809a8883000c02e8b68806f18c422080370006002c0ad80c50162027c203840300ba01345c08b7f0a9a2e0c5b083cd03da01842d18e810cb62dec03386c48c6311041b4800300ba2df2315cd7500c10f16220836900060f1402e8b7d170215f42f843c5888200dc1b48003006a002c05880af013e017402c804d003e1adc3928bb30a8e0e5423e8163080a32ec60483870a62148c1d583c5018a08345858c7d048a19ec10c8277192117c6058809f0a8e190a2ecc21b00fd11f62598ed08883000c01a805d16dd0fae11f867080070d9401a89cb001600d41b2836700060fac02d8b5116ee11042be846d088a2bbc34b8b5e88832dcc31e8b76886f11f432885d887d7016459240e98966301a001c00b006a0d941b380e900b22c9421683c90162027c02d8059009a2dcc5928b510c7a10140b184ad0a9a17dc5af8ac300ce000a074c36516ee00d6058809f0042004c01a80e906760fac3a083671716112420143eb80260084074834b867a13640ebcead067506de02d805714de033451d40e9836e03a423681d716ea2e2a0ebc00b006a06dc07481d7085a12541e48057069628342f883a7096627844ff80bf08810d2e397857d001600d40db80e903ae10b40b1846d0792016c577834b07d60e9c1ce8b5516ca2e14036843687d7016c0268ac9157e2b041c88ac700da000a1a5c3c9070e11b40eb81630afa2bbc1a5839107f202f4033842d02c60f24288850f09ba13a41f5805b009a000c5a281ef088a1ae21f5c05b009a2d3c5b18b470cd618ac6aa434b86962d920ebc46d00b22dd459440e9836e00d418e800b00b203a42168b290c7a2cb2074c1b7001600d41e4872f063a01640eb83eb0c7a2ca40b180e9159218be1d6898e886f013400140e9863a18f42be838706962d9456a858300b62d5402c8b29070e02b4026801d08ea119c08a8131168203a459a434b817a00c402d8b55009a004c00f81ed047e0d2c33d8b4b042a13740e343eb940a2e2a0ebc0570792016450689fb0be20e441d381631416278450880b1013e101c02b805b140201342a68a1314063a1c317899e836f002c01a83c90e5e016402b836713f610b40db81d7092e18c20ebc0570be2075c02c89fb02c60e1c02683eb0b36030c4f083ad086d166e2cd83f087d70fac22045f180ce01b44f0839d1415110602b81d700b227ec0b1804d08fe170a0dbc03506ce1cbc02b8a110afa002c02c89fb085a0084009833f0be206dc21387350e7a110439945f18042004c19f842707ce285201ac72f0016017455d8b7d006a125c04dc115167d00d602e805714122e045bf857d00b22c9c0b183bf0192016c5a9804d0042004c04d8b790b7a170c2f88645006a0cf41c383f1036f14f42884035899213745a4803503d606640db409b80ba015c5048b8116fe0efc02c8b2700b62d4c0108013022a2cfc04d833d0c7e137434d8b4903d619b204dc05d00b22c9c02b8a0916fe058c064805b16a611e4026838708ce026c562839d16f6116c740840d0b4616dc6aa8b488137017402c8b2700ae28245bf8163077e032402680670062170c2df867b0c8a17ac04d83f103062d8429e82e90e392dfe02d805d16a609245c14b7981620174033806d158a309c5bd4abb957612b45ba40e9818a03a255dc0b1013e2aea502c3a316e91cbe502872f16eb0e942c14a0580ba015c5028b6906ce2daa23fc65108fd1cbe02e8b710e5e2da25b8c05714091cbe0108013084e0cec23383a3001611e402e805906ce2ed4665842d0b6e0a3c3978b6d8abe156421f498d8b3e1082074c0e913191a5e1e4804d02c610b434b8003818e07b411f865b00a2168c0018060874b02c404f83a50e4610125adc21b0cc2361c0304b5784b207b4615472788da0cea2fbc013084a392a1a5c23f0332086c33d807f069616cc2fb81de8e3b02bc04f827a8e0b1c1438e83250e4d2d362c183958162027c2a3839508092d0e0108013067e14b419d4b3798160d9c6044a0f982a0d9c60b464f99a237fc64f4643880a14b4288463b8042004c19f86430675127e65984a7196910962958582801f017402d800e85430a64669400b8016109402e849f16fa2e045b4857d05421cfc31d8443085e1cc231dc05d00ae28245c08a0700b62d4c2db863b16910a86212805d00ae282424f8b7d17020324503805b16a6008400984490b6e0cfc1508b48885f)))) (q (q (ReplayFast.packedGroup 6 0x412083c5a30b9e00141b38365000601646598bb101ca041c259849f180e10b43314107800a0d9402d8c5d06ce32cc2d186370162027c02e8057080e14f42a686b3191e0f2c27582430a6d001600180b1013e017402d8699000a09e462f810719621c9465e84b30806101c29e811d0a9a330c6488243018e35cc2d5859904ce0ba40a48dba820f017413c8cc10006016402e82791766039434c805b18be001401983c7197a032408385a30b8a35542d68c3c820f09e434c800300b201745d980e5006600141e38cbd01920bcc2548cbf02c60efc25584af020e324417d81550b05041e02e805b18be01340f6823f020d0bce34c827900ba000c019800500b22ecc1e38cbd0192016c62f804d05e632fc0b183bf0bbe3244217823f1ae6041c2d145df84f21a64001805900ba2ecc0728033000a0f1c65e80c905e632fc0b183bf0956016c62f80ad013e0bec0aa81970272177c082810308560a5c756802100260cfc36f844e8bbf1a6413c805d000600cc002805917660f1c65e80c901ca016c62f85d109e635442d480fb1aaa107c2db8c3c8957016402e8bb300b6317c02682a91956091c14c868f0c1d0bce13c805d0d32000c019800500b22ecc1e38cbd00b6317c23c82ad01de1cfc25582f3059a0a6415486d485e70174648817919560bec37f86a105e512ae34c800300ba09e40198005078e32f423c80ef00b62cac62f43c780b201745d980b1015a027c02684b30296100c2038b0b072214f408e854d1986019c05e8cbb00c2324412183c70b4616942d5865b0b6216640b18267197e0ba42554497813e0084009808b067604e424b45ad8b6e107c07e414b8162027c009814b09610fc610d807a853b15f401080130b6e1374213833d1afe144213cc1150009077612f82f4830b33641b48ce482ab02bc04f802100261c8c13c85310a5e0cf20a4c0ad013e11d46b540978be2100a002c00500ba26b2002c0030d3200cc02e805b00b203140aa80050292177c04a809702ae05645d98ba317862eac1b482f71ae607b45dc8bc70b4616942d485ad0afa17d46a885970bd619140c283f1083e03ec00681dd053a112439f43f180b2017402d8ba30042004c2db833b067e2e741c384c903320fc412f81b48bbf1a64001805d00b601642ef8c6f1786328c6b981ed047e1a342ff45df8d32000c062803300ba016c02c836905ee06042f485a70b9201842fb86031ae62e8c63285df18e5180e02e80591932329c5d585df8b6e039424bc41f01f510be02e805b1d82317a0a4c149063d0a866a685828293052417b869906d210bc0028003018a00cc15080e502ae354a17bc495092d0a8602e80590042004c5dc8bc70afa3b145774149885e00140aa86990006017402d8059197a31bc5e180e50bbe052417482f70542360a0a4c05d0d162f8c057809f04e609ec295805b00ba31bc2c18ce70292092458c80670c051a2e02c805d1cd62f0a217c00502aa1a64001805d00b2015c08c842f0d162f0c5f18e6b0bbf039401985de8d171a641b4836b0892113435286af0c5f26342b9442f8d161a6400180c5015a013400e81310c5e0da4353874106d61254217815b077e36ca353c05d00b631943538c728e8302b400e813100ba091c4cd8e7b0e81266e02e8ccf19aa1a9e4f0869f8afa2bba317c01d0d16017402d8c6f0c06091c1228cd31cf63212301c05900ba2f0c02d8c6f018a00cc057809f0bfe35546258603056e09ca301c215045a089458c8d81190917fe0ab80e5018a00cc02685a30b4a16a42e7865b1aa217ac33180fb030210ac20f849508f60ab4227400582aa1a6400180c5013e017402d8059002604e40a0813b0c5e31bc5e18b1917c6055c0448215000a35c41138c4b190a35540cc82450c05001600e805900ba2f0c02d8c6f19461a7c6b981ed000a168c66985ff1cf6397c642462f800604e434c83690c5e050402e86a713352786010801308ce272e213833a8d57119c1db46a7813e004c04580890a6202b400e8d3502611a7e02e801d047e091c1228c971cf631ea317c13b0272017404f801309ae2f7c317808a8cdb0914336442f888a1134353842f0d5d0dae24b86aa863f016402b811882ab0c7c0ab805900ba056c5e281551726129c02c805d0162027c2018ed1080e2f1c15ac2b51b750c7e34c8003006602c4056809f00ba00741b58403080e0e1c4e589e113fe11c423a8467074604c426b868b0d4a280418f8a050b6618fc58e854d160207b434f4a05818a00cc02e8059009a169c0308d7314062f1c2a68baa9407174c0728669039a1652500c05d00b22c4c5dc8bdf1b2618fa4ffc38700ba36ec6eb8033163a329c31f89fb9b0e35ca4f0c0b1013e3b446ed8402939702c404f840708060174001805b13962bdc1d48dbb18e5272e058809f08063b440a085831da611d4354499f8282364431f47418492091464345f796ae017461581eb18690dae3a0836b0be312b42fb436b8d32000c01985e70b620f6c02e8e010be2112422686a50d5e15cc33e863506d60c8c31f899a8e83125434c80c5030217c60568139003a0174001874109ae04c423181411616160c58e84a70afa17c23a0c139013e004c045846d0bed125e24b80ee8c7f050431f472f813e004c11480888e4f01ac0ce85928d4700e431fc0bf00f911ae010801308d6) (q (ReplayFast.packedGroup 6 0x198a13cc09f054107361b283670066039402d8321039a2c5457c8b1f0b5a15f42e585a915de35cc58141cd86ce0d94072805b039a31e41138c66839b050403380c500660394026827900c236d40ab80c5006603943348663039e07341a283491ab90c8606283670066039402d804d068e0c8463c809518a10d1e062836700b62be457881eb1aaa168c2e785f50cc60d346bd8b20864315f40628367006603940a08321068e01842d185a50b9e354433180fb08560e2e20f844e868f2bbc61643218afa03141b3803301ca013404a82791ae60aa65778c3684f3050401980e50b8d0256033809482970d941b3803301ca017402d804d141e2fe4612814b15ca019c05e822717e202560cc80951aaa0d147304227817a00cc0108013003e13742d6833d038e17241c382150b6619820a5c09f02960a845f8414b80b62fe401981eb0332263c1604095833207ac03380bd1aaa168c2e785f51d1604141a3809503bd03a60018005000200fc1b3836500660454072805d00b60134010801301d2283c5fc8c25084e08c42db833b15ca2fc41cc8067017a35540cc85a1184503a600283670006039407484270462052c08e8663055a191a0a5c02100260cec1c380c50066016c2e884f30b6216a431f806115f22c7c0f585b715e103a6002836506ce274201fc36706ca0454056801d007e118c235846f094604c460b8cdd17c210b437d403f889a112424a836506ce045401f82b701d2052c5778cde82970d9c057809f00b60084009833b070e2bbc63c8c25029604e40a08b1f1c9202246be8ceb044e3afc628806d078619b4644414b82ae031401980af0c56060475f85e71afa16c431f8b1e81d300cc04f805b0042004c6018ca9193a31640628157067e16dc2648c3703d635540cc862b0b4a04e40a0859716061a1c0da403f88920d9c1b2803f04b2016c0f68c79185a16dc633403f88920d9c1b2803f0c76337a01fc0c7006601842d28d510b461114224836706ca0454072805b009a00fc2d6868d0d72319c60b8349047e33a201fc0c7006601842d185f50b9e039402d863b06ce0d946338c17188e08fc3318199069a077a008c2f5094219643124001800a000c02c80570026007c0748a1f01ca052c54a8363077a1d34547801102c610b41908a7f000200e401f89ed14b2295a000c38b0002015c074800300b2287c072814b152a00141de8363151e00440b1842d064229fc1cd85d11aa20c7c3a6805b14ca01341548b430b6e295c0cc8593060e09e454942a980ae016450f80e500b62994056809f083e03ec09c8449032e0bec22182a9151a0a64369438b80ae03a40a58a95000a0d8c547874d0042004c1a54001873617446a880e900ae00140a58a9506c62a3c0018059143e039403380010ace27b41c384968643015c02c8a1f00b629940108013047e033c028838b0ace0e1c19d4011863e03a402b800502962a541b18a8f0e9a016c532805d00b22a5c254801106421b54154858515360aac275855d09fa1cea190c2ad0e7e015c54b8059143e016c532805d05320c84546439b863e03a402b800502962a541b18a8f0e9a000c02c8a1f01ca016c532805d1be62a3408e8a9709520044156873f0643161454d84eb07ba1cea15ac3cb0335052e058809f063e12cc201805701d22a6418f84b30162027c20382b513da28840a542b5875202c4258414b800a015c0748a93078601b41c3800302962a3c1828a9900b2287c02d8a650162027c0268103078e290423e84b3080e0c842a682b514fe28c4060815d0b75052e02b80e90162027c1cd83a30296101c6dd8a98878f18e41b741038072019c07281570c7e02fc2d985af0ba6165432d81d502050e6e058809f0806052e259831e82930e94058809f074e100c083c46b0b0503a600280b1013e01741b38107017a0314074872519962c3c60683a70966100a074c107018a031c05e800506ce03a46498afd02962ffa074c107018a02f400283650162027c0a4854d080a101c1cd83a701d10e6e2598adc8293041c05e800506ce017435b8b0d046205242a485828293017400283670d6e041c05e8b0d018a052459b42c1813e0084009833d011a125c26482150b9a17bc0da42318042004c1d689ca829302bc04f801304f609dc0c5823113fa022a083c00506ce000c02e805b0026007c08381490d6e31846658d551ae630fc64985b709ba109c6ea81c68293000c083800506ca02c4057809f00ba016c0a4872518ba35546b98c3b191e36342a6822f04cf026c2034149800600cc08380610042004c1d2814903960fa426e8ec70679072e1d280b1013e15347638404829302c404f802100260524663839102ab2b2c2014149800a041c001805b18c635cc64a8d55188201645db80e500660184026806d07860c1c0aa85d11be632bc0a48c0d0cd2055c50181cf0b790526058809f09660bec20184070292375a0aac059176e016c63180af013e01342c98727039a072c640860f044a055c0b08273181a0bec6574107800a0d9c058809f00ba168c31481070e4a332c18f84b308060e1c1c88cc707860b02083c10702aa099c010801306960bce1cd82798732160a133c003000a0d9c02c8bb501ca016c63085a51aa2168c0198cc500da0c1c74585ad187d0556083831f0162027c2598403138a101a08ec163085a) (ReplayFast.packedGroup 6 0x29f415080f8823b174408e85ba844f0014004821900ae0254328823f0002045438280cb02ae000c072809f009a00740098363077a0bdc11382e905d62a741548181027204ec5198e7b14f201ac0a0859b0cd60e1c0454227847e032c0ab8057009a007c0c185e90bda052c2e9859900d601a46f9826514f228cc54e82151ca907e600280090432015c04a8651047e000408a87050196055c00180e5009a07e411382f70306052c15b8690844f086411f81150e0a032c07282271be60a642eb861905a5089e02b8aa500820c1408a870504322a8415b815701ca015c0268691029605fc150822714fa1c9c2dd41f980ae002400281f907960ef455c41f980ae002404a80050ca2000408a870505d60ba4133866b043208fc06581570006027c026801d002609e41b182f7153a0aa40c081390276022451982151cf629e40ce81f90c0e3a32154c15701ca015c02685e90296174c03580690cd229e451982971cad09e608a870505d6086411f80cb0d8a15f40ab80e500ae01345528aa1060a010413c814b0b761c9c53e82a10302125407442a180ae007409c813b1cf628da13cc69d04c21a32074c0e500a2196c21585c501d1099e00280090432015c04a8651047e000408a87050196055c00180e5009a019c01c81410296060417b8aa5060a089c32d81030b8a0c8c07d422780ae0f2c55c414b8bd217942e9865b023b0d2408240958012000408a80050006015c0a587050d8a055c2be8ad5023a025438e8ae1042a0ba4116866b0072050405f8dc6823b001402b8009000600040a586c504ce0f2c10c84eb0a7a15f408a870502ae004c08e8aa5019a0bdc577822700d6019c34d8a7913de11b473e4227849201342e0411d800a015c00480030002052c362826707960864275853d0afa045438280e506c60c145778279044e10b408e85d506a1089e00283630012015c55a84a3044e28ac35d427980ae004c035806700da29f44f98aaf073e39f2113c003000a0134113426795720d8c5554227849213ac1e583050082280c333853a8433016c02b869714d1052e08a80b1013e017402d8057007e052c2a584fb157a07342568ed30806074423a83a91bea1ab42758a72839b375c0a5c0b1013e10142038095095a345a04ac0af013e09da01fc0b1013e052a004c001022a001400180b1013e004c1b2803f001202540a48c1b039a30046d6854d04cd073602d814917ea0394058809f1ae6168c2e7811d1832129c2018407075236ea04ac009007e00141b280030066000408a80e500b602545fd8bf515b2089c0aa80bd17ce0e1c0e58bf303de2d6a04ac009007e00141b28001022a02c404f80951576306c0a5c57d0a9a2b541334095801200fc0008115000a000c0a58095017a031c56d409582aa0e441c3811501ca02c404f80951ae6168c2e7811d039a0864573853d094e101a0aac0b1013e00840098154839b35cc2d285b10066073403f4095806603940268adb180a02541138bea843300cc0728d7303da08fc2d185a50b5635442cc8263039a2ba457185ad00da0c1c7458ad6839b08540728d730b46173c6f985a51aa216c4019804d003a007c04a807d043204e409f81cd0b5a2f5c6098e5517f907365f68be91cf62f320a5c009007e00141b280030002045407280b1013e30046b9823f0b46173c31b811d1832129c2038c1d0a7a0ad2004c03f000a0d94001803301ca02c404f804d018a055c0a584ad0806101c1c383a307520e4c0e6800905422bfc64d81410786294a0a5c03f000a0d940018001009a052c004827916b90a860ab80c501ca153458b8ce302820f2c529427982ae031401980e5015e00840098495094e1124150827906760e1c1fc8631055204746f98b23162237fc58242a9818a02bc04f85d309e617a42d481831aaa0ba413d8b070b6e2bb213cc15701ca09e42e985e90302060c0a082e9162e35a457f42a1892a055c06280af013e004c0a482790ba613cc2f485a90302060c6aa813905d2022c04483f904f636e46194279823a37cc3278ce08297055c062803f000a0d94001803301ca016c0a584a70892113413c82a1023a052463442a1892a031404f805b0026174c2f481810272022c04483f907560e9c6358db915c109e6253849502ae000c072800500b609e457a8c690282356c08e4279892a055c001805b0042004c19d83870c6226520a5c157018a00cc058809f00b6100c1c3814b039a0e445308afb18ee18fc1e183070b5e18a41b741cd8162027c2018387080e016c0268c6b15ea1534033863f18da31542d783cb0486196a0a5c0b1013e101c201805b074e36ec63540e9871603ea01fc00506ce0d9400180330002045404f805b007e03a40a580c5039a09e463c8c670afa0aa40308aef054230b2154c36706ca016c633803301ca168c2d285cf0c5235443318497068a0d241c3839d06de31d213cc0c506ca0d9c026800904f20b042be82a906422bbc64e42a99aaa0aa2190c03301ca16946a8898f092d0b06062836706ca00cc072804d19be3afc62880610332168c2d282c10b9e0e743318ceb068a01b42c9427986ca0d9c04f82790542337a004c157018a03946b981ed047e168c2d385cf0bea198c1a68349001109e60ab80c506ca0d9c072804d0afa09e45778c9d1ae607b411f85a30b4e1a342de85cf0692))) (q (ReplayFast.packedGroup 6 0x1442248b43020d014600280030002002400f8095006a0ef408a80e5009a024c2158443088e02640ab80cd05ee041434d873f0ba61d2402885e9047e1fdc0c140999686015c4f382310b05024e00280030002002400f8095006a045402b809313ce08c400780ef07ce10b439a8732801f007c000811500120014765857d0e621cfc1a685730e7615a400740978042004c1c383e107c60cf4398873d09fe0d3439d4093800600140008009003e025401a802100260bdc398834d085a1cec156844f01260e1c1f1833d0e7a13fc0ed4093800a000c0008009003e025401a82f7055a1cfc2b986810c4e1cec34d80cd02ae0ef41ed831d01ca013438f8d2b0e72025c04c859b0296024c0c18cff04c219ca04cc057047e09245454097800600140008009003e025401a82f70d3603940268259012615a437682870daa073c35d4093819a055c1de814b0c1e060c14c82ec806b045402b80210026025c19f833d084e112401a8093131e27ca049c115012e0084009833f089200d4049833d070e039402b804d029227c404c89e68127016c02b8a6f029227a201ac01300420cf41c3833f083e039402d80570072024c01a8a3a812700e403b801300420cf41c380e50162027c02b804d0122292c524840707860c1c29e809301d228fc73f80cb02ba05845168a4301f219940cd8a5081d3015c0e58a4e812f0454072805b00ae01340108013012e019c01c8103155e29bc52583c3060e055c0a080bf01220e1c19d841f0892112c07d80e90b8a173c2c881d50cd1040e04b811502aa0e1c1d18331039a00e4072805b00ae040c4cf8a3a820700e403b80e500ae01340488a3f149239fc11f83c3060e032c0b1815d02c229345168a43094e0ab4227842b01f218b47438a5081f3015c026801d0b621c9c03e8a3d027239ea065c04d012200e403b806701ca015c00e860f023a0a642d88727148601f451e81391cf637d2048c03900ce03940ab80bf012218fa04bc11501ca016c02b804d012e05240aa89f113ce27a41c3809980da0f0c1838157013227ac065823f078e047204cc1550746073204bc11500ae292c4f98231012e2a1c34f8ab6812f08c402b8aaf078601b402d8a6f01ca08fc10c842b085a025c224863a812f08c404f8013055a113c19886c301190256009801f0042025419e80b1070214840eb409585e6007a048c5b30b62174c08e810501320d1408140698072015c02d8a3b047e0394026811d0cf6354410d85ad147101060ab800900060394002805b00ae013401c8141017e1a8c31885b105ee0474537823f150d007e0048001022a000c07280050162027c02d8057009a025407c8069003e05fc0ab81d908060e1c1cb804114d22a0c4f7823f0196050435185b102390106058809f08060e5c1c3815701ca015c0268305008207e423c82ad012e026404883cb023a16c431f89f8812f02c404f8403072e015c123809713ed091e058809f08060e1c0ab805b00ae01340a080bf020603a45318227848629d20fcc041060a016c02b804d03f210b41a489f5020629c20fcc15701ca016c02b81050ba216c431f89e913d627d411f83c90431076608a806902fe039424a84a708920764182804103f2190c04d41f982ae015c1c3839703f202441e4863113e907e602d8057009a07e4531810313d507e60ab80e500b6015c065863113d207e44fa41d982ae016c02b8a6915062a9c11f80cb085a0f24028417f80ae293c04bc3950162027c04d84031442101a00fc005001203e403480950002045400180e500b6015c026801f012e0f0c183817f14d229145418a9d047e055c0658ed482ff039402d8057009a01040bf8a3b147e290c11f81611be60a6430785d11cfe35442c98727033228f40ec8a3882ff0104072805b00ae01340ab817f1502298c6f98299048e17443078d510b261c9c05f819914ee27ac52a81d98bc21cba0bfc1570082039405880ad013e016c02b804d019607645398a670afa0bac1208219029610ac216818302fe29c424a81410806113c24989e9075239020ecc0cb02ae0394026823f0b7a183c501859503b23adc35f409780b6015c0268a4914da2a1454f8157019608fc14c8ab30c1d007e002800901f201a404a8001022a000c072805b00ae013400f8097149229b45518a8502ae0c1402080cb047e04742ee85b10b261c9c0cc8a7b14b6089c72a8a35027639aa113c215045238144f8421982ae032c0284097800a000400480f9012a045400180b1013e015c04b821908063b441dc847508ce07446fa86a8843301a408a8057095a129c224844d0432055c0b18a4c8433160c0578057003e08641c38df90a4608341138a4f0ce22932113c05b00ae089c1e28a72844f0c1c1e18057009a040c22089f5085a11fa10cc0b1013e015c20286431b762aa20fcc163085a032c11f805080d301a404bcde50162027c04b406980d201b4033805713ca27c47238b4d13ed03e600280090432015c04a8651047e000408a87050196055c00180e5009a07e429e8227154a0c1402080f904ca052c08e817f0e4e164c09c814114fa0664335872f14b9099602b806d155e17cc2a940f9843208fc06580af015a015c00e82e905d62a8407c806d00d21d1c5578a370c2a0b9c22c82a30b0d03e602b8aa500820c140ab821901ca013408e8d510e4e) (q (ReplayFast.packedGroup 6 0xa4a24fc0b7093d12ae2558975129623fc1f287ff0963098407744ab9a7a25da24fcdf7092f124c2c6447f83ee386223ec41504f111ae12f825d0fa911061f2825d01dd10be08d80e888570acc6a24409838a0a4a186c527061a0a4c2b084bb1a0d0e3e12f854286db0db41c743af85b20eba1f8c3d70701075616582c904aa07521f5c32308410cee0a7815101a602320eac1d5041a0064016833a87d31804210894b064624920cdc48903350f7612d82ec820301bc03a809d015604021e3c35909f500960388025071103c6078847305020a4c26f858281e311cc7518281052210a47548293081e104420681bd038a34940178d1d01e2027c08a840702a634ac04643c582d2053a1dbc289051600ba1d7c2c90ab2386a13bc0b7014a09da1d5c6810ae5099613283b8874f093410643a585b2162a1cdc289097a15821cac3e507c2249a1c8c3e507c224f21c5c60b0c420bb417a82cd02f20b1c0a981f700ee087a178c25f0c16188410e822303ee01dc1638153059a05e417840678ad2019a1c4c2cb0592095410643838a52373a1b7c3e109310dae29384b709fe13821a8c56f0ac10d2e232840d009610a20eac1d504190d262958e16868f078427e434586520c9c48a41d5897a0752190c04b067d0c1e1948e4285fb139c27183351c550bde1fc84b485e7140c2bf42d387f2153a160c5630b0d0ad6023808e82bb11a40ae408b808e022a154c2cd0b190a8e16682ec85430f3c2a9429d883604b422e428786520012078c31701e234741c242798ad61582133c56509f909961c283cf0775093e204849a848f11c41998428847f000438d423180021bf2113cd890ae508661708218843711d433b867f0c02196471342198ada163a0fcc569096e13f20efc64d0cbd076e2b484fc81d705b4075813081c3038420341d981c609ea0ebc62705d907560d084e483a30c9c21041cf86b213f20e1c335038613920e6c17d0285072e2b1858a836f05f44864175809616e2083c1751be1037e06f810681970f6c06541b580723812049c04b0125066e2348e2c82d705ac6e941858a4238ca0c1c2531a0105fe1c18381081a0c2c214415d825211742af82ca82ab0f9424c414b85b626920a4c1b30999047612781e4820f0bf40cb4103833e078a07dc4b90a42138a07cce6d0a2d03be2a28e6f0af103a614082c881970d9c0c2409b81b609ea04cc329064e1f6a01fcb17155200c401f409781a237f2049c22509ba02460d081c680d3103422e40678ac2353c020c4c3005d00fe05e8dd900c100de6f582e680430aec2bf401f8a4613141b98514802711bc21240098066031c03040058dee15ca001c4eb1971000602c805700120004002801f0006004c08a8a1680270164058809f0042004c1b38037080601a41a58bca806f0d941b3803f00b200dc02c811507462e5a01fc0590162027c01f8407022a36ec5cd403f86ce016401bc1151731000e00f805900120004002800300b60244019836506ce00dc1c38093007e2d745d28bcb159e15f4577863f13f62eb201fc38700b2016c026858108ce074402083a307262e845e08acd17222eec01f806707860fac5d4404188e20e1c02d805900d22e945e58acf172a0e642db80670c7e039c5e48041173d024e01b809304620ea4034409386ca0164058809f0126101c0a48dbb1781024e4c78068806f03141b3803300b202c404f805b0042004c2018069174a2f2c19d833d0afa109c26484dd15de2e7c5d681eb033235542d285b10b2e00dc0da8daf159d02460bc801f0012001400180b1013e016402b80210026024c4f181410122100c0348a2706760dac21381528123000c004805900ae024c4f18141007205e400f80050162027c1c3863f0b5e18a404a836b144e101c04883a30726288c512830507860dba048c05700b2024204ac47502a5024e02b800900b2007c0008005012601a451382310e0e0bdc2be8aef143a263c383805700b2016c50d802100260cf426e8a1903d21aea049c05700b202c404f840708060ea4048cdbb145100de0a083f0803f00240028003003e00dc1b28033095a129c259849500b202c404f85830be20e945cb8bbf17822b34062815b0a8e365c3184037803e0024000800501360e9401b401f80120004002806901221c1c2be801f000a0024083806881230014004806900b20004001803306ce2f2c2be805900b62e94235802100260a745cf81eb03322bbc5d680c7047e160c39184d9067a141c1c383af09d22b3c0ef85f90bb101a602c863d06ca0d9c5de405188e210a201ac52d19f5007e39184d90a21003e2be85108013000c0728001000a016c02b802100260454004801f012a00d4028806700ee00e40618091001e1604235842713c20cec2db81d1070e11d46fa836b00fa28ec5248a39008316bc1838e8a801f000c0028001022a002404a801f006a014404880c300ee019c1de83db00ae1a7c04984490886025c0208a3f001e058c03440938042004c19d8b43076d003e00180050002002400f8095006a1124221872d001d024602d8057009a3b2c5398ab107120242028c00500060004004801f012a00d41ed811500b6015c02881b7147629b44f48a7305ee01b4118857d01262bbc53140938462015c02d81151476089c0ab80e5013e0134009814b030204e45174051803e) (ReplayFast.packedGroup 6 0x161c2aa85148b7b0f0412585bc84273a3c10946b799fa101a0b9c17302151ace6a78e5c8d5f12142c3434180960d02095c12b01d11ab6165816f058d1936583864d13ed1a8e5b38a1103da2d62333c36706c62aa227bc51f1676199c160854f08f2129c156436b86d612dc2b486a309ed0dae25b856906d613da354c06f00e2398a353c3e509410ee6296847106620ee2352c06f00e618121b5c09d06d6149c2a785511b7a0e8c6eb46a38156009c34283588d3f01d40398e9e8d3b01bc0398e4c87870f0c758469b8a5a0402328c13f15b1135e26b8650815302a4053802305cd1a6603980711b610bf629682fc836b14b4270400788e20cc400381b4897b01cc03a8dc2837712f40dd81b48d2f12246d546919d3a008a347c195089d16ae28885aa8d1b081410481c68ccf147c2a786670aa11a2e25f85168d0f05dc24946799a36099a0d4c2571a9607840d4828e8ce7095c3a542a585b20bfa0d5c56109fa06ac1524671803236da152c257054a078227dc4ff0a4e13ec2a7466d87ae380a0f7c56909f107ae0f58b1b14bd07ae0f781ed03d630e20f7cc2f03de316a335c7b304c220e2334c04f018e08f42df46678582373469740d188c611bc098404380860342332c0471c95198e25f85c48277050409d8ad08cc30f441af465f8cbe04fc09d8ade8cbf2b4c0a08bd28ca31944562464f8c9e2afa328cb3f027a2cca327cb2f027a2ce2326c1ed15f5190e0b782c3026518fe2e480fe89330f5c5d3430f861e0cf2129ce8f1a59018e018806280fb005c015833c807700ec03e41a7834e094c0f043cd879a0f0424c462b8a4218aa31ec52b046918ee1ba8e068c73118c240845c87e3156c22e846106320fc231bc56b0b0e1224319c3d706fd0a8615085148c630df422d462d809617820b3c167025d083e0d581e2835f083c10581af0a29175606e84a70ba918ae25c851680d31194034462988f2126a30ec4bf0bfd06662ac85570252384c717400387960664001461b80021c2230cc36519bd181e00087108bff149470e45c58a3e145a2dcc0870b89168e23485a2838714c40e141b58a5a38da05fc0bf03690ed623485b887670ed42c083b2800713ac3198002895f118c2ff44ad859a19e21f9c3f3095912a625887ba87e70adc43384ad089a221425784a7089221bc25483f310d615cc2cfc59f07d512a625486dd0db2163430180e3060512b62268885095a216a27dc6f31d6e13fc6e68550896b13ec75b44ad895e0f6c256844910de219c2b986770cfa18042ce83eb10d60fe44418cf51a2e2052257c4a9095e12d42408874895f118c43a44a98952113444244a9895e12a42c58195059a216c0bc86f8895f065442d84af0ac622143038883084a20540bc85730d02189c307cd850f75181e2b18885032a216c25781790ae619dc340865d0c4e077440a85830a5e14c443e886b0dc2219a301c2df05ba02e22ffc481096917e60be849a877301bc03a83b88bef0edc0178125082e17da068c0d10119100e1e78402821b0edc08645c7866e171a086c47319ee043401745f7821203ca2fac1c50bb917c62f885528be70cbc20784288a73068429c45e180ea17822dcc1270b710f1e2d583c68bd702dc2f545f1849a145a2f7c24d04150c36050830c8bdb02cc6ab45eb814a09ca2f4c4030aa5179e0b786148bc30c2c0174539816e082a16ac2d50a72187430d410581ca041218bc31706fd177e1fc8e4a86e30dc41d845c188d2106c09385c107e211822e0c4690b8211741c081271a39043609280f3021a053a2eec5d7052117662eb856086130c242eb4187830e295c6188c288baf0a0c142802e8b8f0cbc2e84187830e171a2eac3d30805174e1f084a08ba31b1c1498283005d061e0f781e914c9048e0918187029d173e0a98151030e185211dc1c10475173615d82948b8f314c6188a7e89cf11cc27345c588ea37e22e0c46908b516e620d845c8b6f0f9c1ca890e8b5b10641c045ab8ade13e22d2c0010d95168e09484608b430c241ae459787ee0ffc390459585b20b1a2c9c31d0009152e194854a8b231204717456788de160a2a6c18d0de1152e19389168a870ca4193890e8a770b8c2c443fb87f60fcc05c44c184b61ff2012c28100490fa6135830280831304020438b865610a21a8c04b067a03c601681c6804b00941498d25024204a40788351052634940948473107a23fc3ff857704b60e2a078c0f105b2068416343519a7a0a4c692812912ed0bc620a84c106a10096178802507d225ca29bc25f0fed13ee37985511b9a153a279cdcb10d513b62ba84e9836238f226fc48f0b0d0e2e324838a85e30bc426cc2811a710bc61f48d3d05e2372c26c42f187d234f417884d989b2137c4bb44e7822a054a26fc62f0652252a178c3e91a7a11d44bb88ff05020a4c0d8883d0aee1924178897489b30fa44b042f38aca0bca04ac08501290ebe12f8cf5075e0bb2264c2611091130e0e984ec89670f5c24944ab88e604a4749449f83be1342012c02507d304a414084aa804b369c01243af8b3a188a186c0b5080503c616c8e19093e0832012c0f112c20ebc0788737004a25dc2b983e90ced00962b1802483ab096c67840258a0a0a040ea8125004a0c320eac52703a90ebe1d789708957349414943af850212ac1d782d90242386424f820d0342))))) (q (q (q (ReplayFast.packedGroup 6 0x40e0850d0e2e187437240578a561542026c0010e321b442b88231015e027c02e805b00ae013438986b50a2209ec13081eb194e316c54480ef03620ef40e980c9069e33fa026c0010e32000436886b50aee19dc33e86810c1217f42ce8627009a018e71e86e4809b08c413080010d2601340d881c103ea1694111838f19ea0f74061806305a2169c2de4619822a394a302c52f0acd172e75586b08b93000469b86e4855b158c2268eb3055916ce3468e188b5312fc0ed448b891601a227ac6030b11109e0658ab70c323392109c5590b1101ae032806b023107f60258dee80a309541094009889234e42af80090852119402886b1056e34dc71d81fd038a1af40478773115e207c03c899883fb34e42af800908521194028844b1c7606c415b8d3711a2227c46485b3115d032e0658667155904d609a889907ca22a209ac3e107ce22da004c5a9056e34dc6a281fd1a7215642258e3b050a15742af84f5009605c409a81c1084e0e2c00488ab11720f844e6840104da1c14295855103561432004c2b71a6e38ec09a81c1063a06c40048cff114500262d482b71a6e38ec27a8d451a72157c14281fd009604d4213838b03820c740d8841f0ae619fc32c8cff11660f842e9800902f20e8420041359c76012c15b8d371a8a07f469c828509ea172c09a8427805e000430241359c76012c69c82850abe0adc69b838b06160cbc2e488c9084e04d2302c6e5005d172e71d84f5009636522e4c2b71a8a11cc221833b0316054c72d873a8b5313d42d4831d1c7606c415b8d371a720a143038d4503fa012c017832f11a6112c67f88d88b670c9467f45a9856e34dc3038e3b1a72157c6a281fd114216a411e8465118d16a612381c5037e012c02388b111a6208435883250eea01e458444f5850634e2005c52d066211c400544c79a360612253c56b0a7637dc2a785510b0e0b946cd44578c0637da20cc7090a29067e0bb86f2818f379c022819f0dde031a18bc45707ae0c5a203cc1d071a2baa11eccf70851080e2b081e1883607820fdc18d08de053a0f0c419005d05a63ea8bfe82cb20443dc825f0fb1058605a837e82bf0ffc2a940378142028c24080370b1904162168104827f149426382030a2d04de253840081ff081430240fd825a106c07940e7814202d420340c783c2343a062c5570aaa11742c08516817f13141be851c80f70dec2c7406b82d20bec12882e704fe15b4155400d801a0532030c14d02a611a42f3405f83160c0a006cd8b026d00265b5821500be2a54019800901fe03f409c80e501ce2ed46fd8bdc8013085402f8a95006617242e585b30b5201846058009161a02f403d8139027e059c5ee4009842a017c54a8229045a31fc649800d001101862e585a90b9216cc10a805f152a00cc06280bf00c22c34114822d18fe0034649405f8c2e03645868c0b017e050401c863f0b65003602f81ed199631846a581e3195a333427a8cbd079600340af816502c22f746648bb50872396a006c0c7009e08f403581fb0b96003407e490d81c6101a442c50f01f51f6e1f2854481b303646b346e9800a2372334c04b1add06de4c181b70f5913fe37484391bf6393a109c5590abe084a076c0ed02e504d609a8460896737843ed436b89fe0daa035c06b0cd10a8628f82a0805300a425946d38a6234d2344c2290d110e2e238838a83df12fc0f74063817a018a31ec26d0c7917c62328e248b8314846ef44df8ad6137a0b6c51f1c0504de0b68136839f15940e744b3802e17021b8c46706e110de28f85f0824711a40914105886e041222cc45909650f1e11686d28423082c00f8211016e0f1c1ad48399a8232f212bc25703c91ff6379873d1d6d13466bc84d08dc31974370401182fa00423f7c4711a2d077e75081df1d491f762958dec8fb7341401247d58a7e303a3d9cc250afa302a3a6ce710ae511b60ef84ca85ef11b417b474983a631ca246c48105810846108820b097e02dc1ad43a5891a0e9422f845b02de36822c7c0b9091604ce09983a58b021ae2099c45f08b604cc2ab855b074a08642c78e570a391d1e245858683f701ac0fd41e784ae079a159c2b31bcd1d061ed84ae8e7f14b46e7473b8086046235fc5210d7d0c2624484131c6105c602e8308826b04bc09a817108b5026604c873b0fdd0d6618983588e7b095c6e8473b8fba026419187e0813302643ee40db81b639d426c824c8e7315a42c543c3879e0dfa0a8c04702a101b603683c2832f05a40cb80a305cd1cde71481c10df51cd60e085810b8e391414947338836106468345b78b6e0e544a647318a461d3a00fc02d003e0842397c3751bb912d628184b48e5b131c36e472794fe324c1b48c8e8e4b00a400b81c68a830f942a0472381a2160a38fc52919f51c760e28e3c8e2306fc71e470980ea0f5c73b44b382e212ca383c1710c291c1613682fe8dff12fc25c8506861f147c0c2830f0a291bf60718d128df714bc27246f1824a0b2c114814c8ddb005c19d46df805e131c10486dc86970d2c71e46dd86ea378a36cc1bf05251b561df81650cb51b4e06a8047011a340c6b846cb876614c469084670775078605181e08d8b149c2a946b78d6e1012126c24d1d851b0e0a5866e862b0c446f48185062a142c2a385148d7f12e427246bb87a6129c2494381870a0e04233845c8d73) (q (ReplayFast.packedGroup 6 0x167431380bb0dfe17fc415825f19ea077417683950b6e0f7c1f6815902fa092c29185bb0a2e16c40fb821d0076087a05dc5730d02189c05888eb0e1a1c2c05d89230fbe098417682f51392033414b81d3023a270205dc53d016223ac49280690c3a20ac12f82751391000e0e58559124a01a400182e3040e0b1a001c001124a01a40e585550bfe20ac05888eb0ac624a42b688630ad2248c2b58559092a1c34385870f03d60d7c0f3858d090e02e405d80d50a7a097c29b812f0ae603bc12582d10a6a19dc34085c30cb6182431386450bca0bd41f7817b0a420b1c490850719e600142ba81b313ae000c4e0417b8a2e07dc10f80790301035600081eb0e1e079c2c68487017202ec0e585690ad60d7c49280690aaa17fc41589230ada218c24a80b111d61c3438589270a3e159c2e28e0b02be1e2c6798e7901aa1f7c0e989c3137a269c4dc8995137e0f2c0bd824b00f2166a0f3c00103d6249403481cb0aaa17fc41580b111d6158c494870f059a0b9429b80b9124e0ffc28f81e70aa507ae4928069039615542ff882b016223ac2b18929014a12142c682cd0a6e249c13982a0839701a429d86af0396113449441cb800202c447589250e1e01a40e589270a3e162416682e50172057c0f3c2590fed072e00080b111d6249438780690ae61a0431385870b1205dc16680b905da096412f882b0a4a081407f85ff0a3202040cbc4c50c6504be05888eb0e9a09843ef40b189b201a203bc51f0aa101a600080b1032e01dc444889f00d2228424086f3025e05e4257858d05be0b7423185870aae116c6b283ff0a1d065e44f8069091a2282058c077111202c462b88aa816301dc444889f00d22284240812f02f215cc33a861113ba1bcc45286eb109a12bc34b858d13be227433082cd13ae13ac216829e80d31b9c44f88a700ee22240348197115602c42b488a50296213429e812f0ae619f433a867f0ca6184432c87bf03a6130c14d824b079a056416a40b18002147c3a385890b0e0b7c23c826b0162154a0cbc00100ee222445380690296213428f86e709ee12d469787bf114a0b740e981e50afa26da034c8a7113e01a409bc5231a6901a609a80691a5e163423c813680d31254200813500ee22240348479026e0af44e641379a5222aa034c07711120b7c09a84950802229c44f89d9058222ac09b86970266227422780691bf6268468d842d13a904be03b8889114e227c0cb88ab0462079c0e582df03d622840978401026a08fc17c89cc825f119c1ba85231c62117c681841b025d08fe2008135135d07ae0cb844d1155079e118889f00ee222445381971156158c3a386e7090222840f3890d1a5e000430182fb01aa26bc09a83750a461aaa0f3c89f0902228411881971156229c0f385230a4207ac225889a83cf000444f8489090208c445480771112229c0cb88ab0ac61d1c3738d2f0296180c0c889a9136614fc4d7840106ea380c44f88a7032e22ac2b18747114a0d7c4d684eb134e33cc39681e68463000444f80771112229c0cb88ab0ac61d1c373814b0a3e12d42c4884d0f7e0b0445282dd0c06074c0f28271134e36642a94197800201dc44488a7113e1b9c11886970296147c14c85550ad217143988515114a33cc1bd8d1b032e163430182710aa6057c34189ad136613ac4d34231913e04dc11f82310d2e22740cb82990aae343422d845d13ba346c6fd89d7085a268a14cc1970b0d08fe000857100ee222444f86e708c6119c23288a1080204d44d7844f032215ac3a384f4846338844534197913e11e4240824f114104de2b988a7113e11a42c185211146148c44c86770cba1b8c2658ea503620c74057889a80ef229c44f81371156065c23480770b060d0c29288a9103a1a840ee40778f7e05e444f819708d2054c03b81371156229c1d5860d0b06148429288a30d8220720cbc1371156229c44f876f032e228424085730cee1904300823102f212bc1ed84491136108c0a087bf096222a417b851f11320db435c4231826e22ac44f819711420eac313848104030aa417741978ede05f409b88ab0ae61be433f82cd0cb218a42c641378576351415d844d1142112c44d81370ede05f44d5856305d2065c2c441f58caa17e20f5c8a3092a107c44c813508020ce40f54137883e229c44f84690686160c16085230a42226409b81350672228c0f5c32913a1075e6a184a082bb00040ae8e2f04020782068c2cd05863ad417740cd82b21d34077824b0782033416b40c986ca319a000c2ad0001000e182800281873834305405d856e3ae2000c001047d01662318ea280030164000819500ba0c7a02cc0c30c8e186c3038001056e0c7c0bc824f08f2016414840c380120002058c3db1a5101360268292815f0a4c2af86b080bb0adc000405980ba01645b640ad864e11b40e8409f80f2088a031c2810b29016e23b858280af32340a0864c809b157c214401d8a1207aa000c5c905621724000801d05761c6a00ec01d0002013436885730cfa17f402b825900021ad404f81b1049a33c438a86630e2d015e0008062803b000435a804d0da208c402b85a504b60074118805b00b215cc62d8baf0d020a640eb401d80021ad411885a50ae202c4056801d0ae61a0431383dd059a1b9475b80e90a1a3a8c068858d1bee114c2494057800201342b8805700c6) (ReplayFast.packedGroup 6 0x10a40268411081e06fc0dc802e832f12240cb432b8146344216dc48f017102a616d80a905a90ca62f38615090e162a0bfc473025212ac2458e9102fd0c7e04385ce862f0a340fe416f82de0f12187c1310e4a38f2175c4df05d500060008418847b000411e430b800213d2101c0010405078600081e0860b000425342fd80021cd217dc0010e650be600087368083000402042f780021762175c00108ad0ba600086b285c3000431642df800238a216bc00109f50b560008602859300042ee42c5800217da086c00102190af600085e0856300042fa42ad8002175a150c0010b8d0a7e00083fa853700042cb42998002174214bc00107d1019e00080668513000417e427380021b3a137c0011cc909ae000872084970004137423f8002341a05cc001017100be000802e8463000467b41eb840a07aa10cc14d058616220f5c0fd0b0d07a60be81dc83cf131423e41e583ba33d40bc87408397120471841af890218e42d6845e80f700042948b3b06ea1cbc03d81af074a07fc1378d310b1d06be29483750e5e1cc40d7855501fd072670184bf016b346c27e407b800202dc05280b500f5065e2b584fe8303120470f80d50b1a155c2b685c51cae18e20bdc5291a6905b61fe82710aa504262ac855d0506162469685c481ff09542c440b18a5202c41c9854e80d309540d7806904a503f66ee81970b8902ee75b8569097e02ec0b640bf8a3e12fc0b6866d1a160dfc01683468177342c03481aa8163000428f854f00ee2cec35c85151b9a15542c440698aae0c5c2c34049811e012402386be80770a2c08480fc800702ec001400b88ce0dd436e864308bd000e05f800b000600ec49c85691c3e03fa01dc03b017e24fc005891b016223bc001806908f21204496817b12663834751865708d217e43c6417b800a0d141278dcb02f501a605f893f016223bc034821910ce15dc33e85fd030224cc1408e3d1c7e06c441881d50fc90606276806882f705f43c6403b817e24fc05888ef000601a42b9867f0cb200ec23c8481125a17e424d878d02f23b320acc50f0d9104ce48e854b126d02fe0058003017e03fe34b844e81f700040f08631005d03562aa8e1e817f000c2318481068600ee01d858c8017000c206846508520c7474a806900160354099815901f6001405f40fb80020cf431d812d0dbd02fe0348003081a3a542328429001604cc05f80fb01aa1124225832b06160c3c07f40bf800215a425f856105120a2c1db85e1017e0b142304159800611940058e91089620cc09980d50016000c2068465085201a410a8e3d038e024439686708267000c1a5806881ff24442008507126a0f944ed40fb8006103422480d51256112c49784650b2610a206ac0690006000474a840d08ca10a419b85f3076e34dc71e811101fa341a005c003081a11242258465085202c403488ef127e24b42bb867f01f619640058331033224543c6817d09423a8c1c8400b88ca3a54206806901aa002a07dc933000610342328429063a01a433b865d09d2133a005c001081a11942148e95001617cc19b839b076e00bc2b0812d07e1035600086770cba10a418e8069099624cc2f9833709a60edc2b040d18002368a01dc0b101aa00ec05d88f0807715c405880d500d20b8442c803b05020b3400187d10ae619d4308829b0392074c476856901a1035601d80690502000c06a8571026603ec25f8e1f0ac2104c206844e81f7000409980d50ae200ec034869905020b8c170800303ca143c07f84b901f606f40e2820281ff01a41408d7901fd04ce06a8571007601a417282e305c2000c05885570aaa15ac2b481990b0a38c40f2850f0bfe04cc13a8d1b02b203fc4ef89c1139207a43f184eb13ad0566290812f9db61b2207fc5710a1e15d44e087e110ca074c49840d5807601a417182e1016203542aa85690ac6079449d886912821f9c2ff81d304c209d44da40d5807601a414082e1059a000c05d886912821f9c13082ed0c42184c14d81c903a624ec068c4bf03de15840ed85110826131a05dc2bb1a6e01a201dc2cd000602c4477893d007624fc246892d0fca098417686230b3a1f6c48a82bb0da609d44e3403b816223bc16687e504c21fda001c9250076249c28f8003123e02c447580ff0c42195c06a82590aa60f6c05d82cd05d612742c640bb81fe1884492803b124e147c001891f016223ac177817d0f1637b405d8df71a5e113a05dc00100d2249401d89270a3e03fc31080d504b2154c1ed8003123e02c447582e305ca02ec4948d2908f2161c35c85551aca145c06b80d08177000403482e110c60b8c492803b124e147c6f6891901761c3c28284b51b9624843ef81e512460ce42a181d3137503fe00089250076249c28f870f00d219243098573125234bc25a82cd05c21f7c4918d3310c50356492803b124e147c00180b111d601a417682cd019b16246fb858d0ab2155416484590a2902ee492803b124e147c001891f016223ac2a8854f09ee09641ed8929075634a4313847905520bb201dc0b111d600ec16080bb124a01a412c825f1056149410285ff0b0603fc28c84c5073e18ca05dc069007634bc16682c108f214f4001891f016223ac17686230c4a167432c85450b6e12cc2fc878a807714f4001891f016223ac492870d0e1601a4494812f0ae619dc33e86810c12))) (q (ReplayFast.packedGroup 6 0x23540be8d850f9501fe01e80530ae61a0431386770c1200e4027807f01821e74401895107ba096c03c83bc81830a0434c85730d02189c33e85fd0cee178c38e8e3d036206f469280830236030203fc5730cfe196403f40c182fa383c6c2839e81071d643cc81d504fa1e9203fc83f0ece057441a40539126013c3c38039104e23cc03c803d0ae619dc47f860100a623dc1f588ee80a738f41a58695011e0cbc0ba899c809f00e4012803d00a615cc33e85fd009e0be423a87cb0d3609d41f681b1038a06f441181d504b623844e388cd051a09f2027c5730cfa167401288cd1046235445a84691d46013c472405380720094449404f87ca33d201ec03902b6013c01e88db12e6120442185730cfa17f43798e3d130a06c40ea8808807b00e401e404f82b615cc34086270072013c01e87a1108625e40be8d85101100f6276803c809f00e401288db0072009401ec5730cee1b8c41181b30f9500e609081c3024214c467d8121010608540ad8039009e1de446a85730d02189c33f86590cee18042f1817d1c220bd437c82d1059e230437a84a1049e033c36a83bf0b5e16fc6af817d094218bc211803d01ea047a027c47100061de446a85730cfe19640be84a107ce1094472403982b60484041817f0ae619dc01c824312f100e62b986810c4e19dc2f1817d1c220bd437c82cd059e03a408d81431c1e00e471e81b1009e09841218808809f0e1c10a80c100fe16d42cc85af0ae619fc32c867d0bfa098c250824f0daa014c02781f282ff13b43d0415b912613b44824121810604840bf815b066e08cc460415b8ae619dc0ad8121010615cc33b817f0d02189c32e828903f60a8423182d90b0638f40d8822b0aea386440484ad130d0a864b08ea512e50a264608ea511b507ee041812102fe15cc33b81fb0cfe196430085e31c7a06c42ba897912ce05f425086f908420e34166842f1c1d07ee32e87910f423a943c9417f83f6112414485730cee05fc0adc95502b61b8a0bfc5730cfe196433b865d05421a5418e815d02fd0a864668973048738f40d886e283f715cc33b865d0f221de414487a105021344192878c82bb05f42e980028243048419b8892824323cc48285730cee1974449828109a20c9447740839a0a048404181fb116a04a44a54121810618142b98677010607ec0c68e010c021124090815d1d42236a090c12111810556460812912c1020e0aa8083046715cc33b86010541020e0aa80830ae619dc300895503a224520adc1b1057d020e2b986770c0205540418ea112f1020e2b9867f0cb20a1c3a288db010625ca0aac15502b60a244b28945046625bc1f284b10ff108ce751846912c1056e2b9867f0cb2056c395896512c2020c460415b82aa1f740ad895112ba1fc41f784b082ff132c4bc415b8ae619dc0ad88db02fe25ca0adc6e10005055611984450466110c47b83f112121c0c3808139120615cc33e867f0b3a19640aa88f30a62021c10d415587ca150435381550a8a0f34121815b1ab108ce47c83fb120608cc47c83fb1206181447988f907f6240c4828449050e23da1fdc3f112121c0c38081390ae619f433f859d0cb21034479853107f5103635383e502aa15040ad854508f6090c6ac43f18a56159c29589030ae60fc447983fb810e091c10d88f687e315cc33b86010fba23dc14382a112090dc607b807e853304b4108823f09ba36ec1b841c3838214c414981c30aba363a0e1c1c117a20a4c14c855d03850fbe1f380028517074c57d4233831a394a0aec1fb031a08ca090ce3d024204940ae42178446087c0fb8e19059a0bb410b866a8467380471e828b04650fa61df80c105a20fa2150c1c1054109f625b827c87db14b4149855d050a0a0c272832d066a00ba18cc55900a21622014c02903c2168c0cc8203063200ba1f4c2cf0cf5091e74c8183048e186414843df9b72139a08fc11f1c1d0f2e18e86948543108418e82a0866f070471e42fd86621a52144c2fd17a207041508e3f0be60cdc1564211842208fc1444231847e08c21b5c3dd09920bb20fec36b03f90e2e0de829286d7172c74c832f05610d3e0e9834d09dd0be623a8ea285b7352c0d38e1885b3118c21241fd852a07f42e542d789220b6a15fce3d11690a8636382f90df6157436c42478abe091a0b6c52902d902a616c80a885130844144423185423a6411842a786d60b5a014c02b0051084625d834e80a30afc02840ed854e03b20c1c40f071501b60c1821080ab0154036428b85161bc217ecbd105f90be65e882f885630ac414a42a19d320a821e0c56f0aba0f0415643c5864e0c9445643c186aa13f2123c247055909ae17282e304d50b566fb848f05a908ce090815d84661c8a041c4691d9a38e40bc8083093611e40ae427d8ad2080a118c0af0d620714118422d845a09f21dec2cd08fe087a1dbc3d30de50e960be86a6868b14ac1a2863c852f089470c418f89be0bac050818f052d0e7e3ac80790fe104ee327813b0ca22f3a1cdc4890b0d0e560be8d8487230d1411a4231837a08c2045c0d701150ca670f8328871f14b469a437b882e08fa1b6c191052d0d3e19681b4868f011c0a9423b8a5e08ea186c30d1a910d16045823685a700b400d81c681fb14a416940b5816a380a034c51f00d21622066c51f019901a603480fc808315a40208560809b) (q (ReplayFast.packedGroup 6 0x2ac37e858681570adc0aa409d84ee2432013c015004e0274055869900461a445e886b70a220cfc0a24083856e0a442af855d00fe15bc04141018d32008c2988100819f052c03f8447019d038619c8144819f06ec15b811f1a6e0a4411c80cf02e2000c28780e0819f033c001406b856e34dc14a807f087610d4035873883ab09dc169835a819f143c067411f856e0a442ac855f023e19cc2c4411f80fe0adc14882950376002408f81c50382056c1e0411f8802144419c811e819f100406741bb829606ea0e8c2910abe15646bb417181ea05c20ddc1bb039b09c403f826d02b60baa0e1c249048a322a0ddc14b056e0c0c0c8807f054a1a4417540a984e20baa04fc6770cfa18242fe81f10376027c05441bb905e074c40940f1809603c20d5c27908fa0dea054c0a910c1015e02b86a2827b135c75e83650cbe264c0d5813d166106ae59e8365167d065629485830746154a0bfc3b10622109a06cc0d907c20f9c3f940d9900a0f8c3f6407f81b201fc01041759282245c1f2892e80ff062c03f4021801200820b9c3830679038620080e082bb069c315415b8d32008a0aac0cf0005047e070800280bb346c28e402181b20082028c6630c561432010c0510042047c71d844d00fe06441a1851f1a7634f42ae85150a2e017473a85528193024407b40219c761364064802081ef145c28c807501a1032603f868f00fe055415c82ff00a203240de81c109aa136c6968516819315ec0aa80510a1612fc15c82ff0322052c69d855f019203dc1398525037e0e44352851b06e60ab20aac0511cea18ac288814b1a7619bc2ae862b0a3a19e4285414f8a4a145a090c1d30275014615b814100a2008615b82910ab2008408fc68f00ff0adc08f830080bb0e4c2014051856e050415b805102aa0adc02e828f00fe15242c1855900a2113c251858680bb014415b815500a20adc3618d451a6e0a44142815d00ba113a028c2b700a20a52054c1d31225014603f85050a060adc2bd80511a7637bc18b801b06ba048418182ff0322000c054858707a60222090c07f0a0a014415b8d3d0af6052c0ad872502ba1622028c2b700fe09b41d0852b0e0a064469d8051084a0d1411b83a90691036615b814080ff0adc14a80d900fd00ce019812081e303c419f407f856e053c03f415d82e601aa0adc66f1a960bfa06cc2b701b10556753844e829f15c4227805d032a047a0a2c4270005050e1e8890c82830a5406cc0d9090504865378a6906c629aa08fc29101da046208dc3391a2e042e1d68e9a81ef352c2b28def0036073c064c6f307b206aa019c03306d20d9c6324033819231ba018c0330062264a07ac04b052903a63fd834d101503866658a9906d232da044c8390112176c54a40cf9532332c1b38cc081830edc047c90d01c20c0a044ccb106c62a3a041c1ab0b1101fe15b807f1a6e239a03fc44b056e1ca4001814b00fe142c226857b088e0adc69e8291052a157c2ae82850362020c4e688e507ce25944bc8087864e127c0e8408381ce3694085811901c202dc1e8874b09f901fe0a580030a02113422382b71a7a0a4414a82390abe157414284dd09b608fc2c1807f139a23941f388d480ff100433083930635001e00383b9066211c429685f304ca011c11e81bb0112029406b83851a5500e601c83f30072216c041876b10f205f4060807f0af21a0431381c30c1e205203fc03900fe021c43e407f807221e442d80830ed60304047886f070e08540be86d70db615e437c86770cfe1a0416685e30cb2189c250849b05ea090406786d50b5e01fc08d80e910ad023e43e8573011e21d2060c03910b6020c3b5887902fa21ac2bc867f0cb2174c433408f87961bda041c03907e6020a043c8150aea06cc3dd4083807221e42b9808310d6021c0128856810f14c40438247043621ba041c0390106220c43c885b07ca12a2041c03901061a5c43a4083807215cc33b860110ce020c43783eb09e5020e01c887110ce21e427985730cfe196433e863506de11e443a86950de60c74676887e80ff05f40e683710289013e2f98230807b214442a8287109d00e601e804f006a00e2029c1d3136900e603f804f007a00e404180c10ae603d434086270cfa167402988e503ca2332029c5730cfa1674340862701ea014c22486770c02182413a80f70846108400183230e3a1fc40478d8504b605044cb40f7928a1fe44b7807904ba085a07ac5730d02189c41e84810f6e0aa41b540c1807a013c22485730cfa194c33b8601054e111400180c107d61fc44a4834f12b103063fc895f069e25aa041c5730cee1804027818d08de11240a7800302aa0fac45a8ecd129501fe027803d006a013c22488f711e615cc2cf88ee80a71e640f287a8809f00e4027803d00a601fc06085730d02189c33e85fd0cee1824041883f10060f741668e1903ee38f40d881d5043a25ec153897e81070a0439f85730d02189c1c3811f1c7a349408d80f7037a07140d882810d3215cc34086270cfa17f4041817d03ba361440680f50ffd03de2b986810c4e19fc32c86770bc61b343b3817d039a17e470782f50df2128407b83e8823f1e4c41b83950ff101fe01e80530072240c03f882681eb14b4233829880ff1f5c47f84671d46242412e80ef07ce23ba029c039009e014c03f80c18ae61a0431388230ef2) (ReplayFast.packedGroup 6 0x197405586d30a12273c2b986770a120adc0068307022a222c0be89b08157234c75084cd116206c4149855d0e61008e28487c3117e074c09f81e31381002e468800b00460024003842508ee02c428681c1030a0e6435f400b800e029c284800b056e273a005c0230015029e0e088848047008c46840718aba156406a81ff0b89008e0118da90012023a02cc3c51c85008e00384b9029e07fc0008e3f0ab20352004c0070a4a3b6c004400d91ba22443e4814101550026468800700121494728800b918e15cc34086270cfe1964446812f0ee5001e00080cf000e002c08480fb0045001e000800b00b201c40e28035001a113c17e8006801b12f400640718a5a0a14141855d0ab2157c27184e5066a0cb415e82ad1a3a143c03880a71d2e381c757405980b2033a062c3d50b0d016600581090aba148402c82850a2a12f411f837d02c1016600580cf02122212005c00b0521008e28489ce80330d4434a400b856e033c15b802300b2002c09082930a3e03241a1801908aa11442c685871a5a0312097c5f902fa11e410041218a3e377428a855501fd002e011800b00b2113c2938eda80b3016407dc509056e09d407d87cf020a225a07dc2b701f615cc33b865d0a12048444881491035048613a81059392098412d882481f7142413a89c90f9a1ef412f87ae80b30adc0678023097214843a7805880d30984034801107ca22e2034c84110f625f40ac895280b3148425c80230a1e04bc28a400b856e125424084630892002c0c08039006e0fdc1fc81af1cb60164330833900d6143466c8b7719c22f041e48163020900de08a84ae80170adc01b80690016033e01c88e680d3142422480030672045408b84af1322274c330836513ad00de15b803508c6120470f81150aae12bc22d83cf006e1012011c2b70242008c067806901f6233207ec85f120e23ec1a6874881f714a428680b380ee153c2f585ed01c6399c24b4069919a00b628f80690aaa171428a80fb0b1a0f5c3198493005a02cc10540cf856e0484011801b0072234200dc01b0a1a03f200dc51f00d2155400d85c501220a4a011c12102da233429382b700461afc3158185019e1cfc227416d8242234415b8039006a061431584b90a4e03ec2c6849909ca39cc684843682430adc090850904ea233c446881f04be2722090c2b702420274468404b8802012c1308ca882cf045408b805682c3148425c85150a1e17045d385390c55048609088cc82b3074c03c8af2824300d4070c4b90a4214547288158819f03ec06740c98e4a0322054c80710f625f4090879e804706f425c862b00460384054415b8be60b4a055c261044d008e01180ab0b8a10dc739412b85ca04aa0aac5691d6e1cf427c414b8526051629184750aba0a140068515010a0dd42e741338a5a1574156833509c903fe07f80d480d701ac099414380060ce4283806b13a5050644888d302fa1dda08fc8b911be077c462411b88020222056c795015a1e8a069c481076a157c2ac80d2820315542e240d3865218e200dc01b0aaa034c35c85170b1a03ee696825505ce00b40b040e186f2145206ac5891ba2161a069c6330a29033e24c858c8047147c01180690aa615542f785c481830b9413740ab87f20fd405485c50aaa16243438586815339cc69680b3092d008e03483c3004501d603a88dc813b1a84467881f111a1dcc0f488c6811f232445d8287115d020e232819680ff15ac34b806980d2161a005c48101aa072c0058da080eb22dc14388c280e71204231801f01f501be059820d0d5901b63b487ad075e1e22035c06b00da25a2011c555004501b6191832712ad01ae1928327128d012e6778174803f118c14e400d85020ab400f800c8047147c28a400d8aba0ab41b98de280030adc0a086ef00fe1a1400082b700fe0034025802300bf070414a404b9d3a063a011c07f088e003400082b700fe062c00481191ca6144421d840101c1003626c800103160adc181815b00020adc01182b1003600ac0258211052a0464116800c8097000415b8023052a136c08c83c70019008e0118001056e017a011c02300fe056c00082b7031d008e15b82911c76027418b866f0aba008c03581d4804f258c191894e8047051428882670a150056192832712850006000844500fd000603f84470296033c00a8027004601fc0008195056e0c0c025831105d60ff406983b2809701fc0678015004e012c011c6990d3a008a025c0830de5009e0e680158002033c15b807f002a009c025831100da0a5414885590aba05c41d98047055a0d4c28781b51bde0204185406d87a2023a025c0cf002a009c00082b700fe0d5414a8d370522157c2ae8285050605c4156823f037e011c28880c106aa0d5c1d9843b086a04640b383811d0601b407c402780e601bc34c80231d36040200ac0010012033c15b8143002a0a54148866f1ae205c41d9806b0621005600a806f00ea1a6401183b317a235b2000c009019e0adc03f80270002012c18181d1010705b416a404b8012009c00080a900fd000604182b700fe143c71d8001009606fc0018427013a046a000c083056e01fc055800102370c0c68a81d08003002401380830a1e38ec15b80cf05220a141088283038e14c4055800300fe15642ae84270b12046c18182dd0632064400081d081570adc14885590a1e)))) (q (q (ReplayFast.packedGroup 6 0x1bc18780611d4501460288342802301a4002801100fd01d60e980328023001400d844900ea17b42f584931a6e037c12c8069008638f415a81030362068406d83a70a3e033405986b9059a0b0c0498d0b015201ec31085fb03e21e6c09e84d7002205f448b893b09d6101a03ac00500d201d403fc05b0c5625da03dc3dd05de1da40be884080eb001400d844900d238f415a8281034201d4692820d00de0c3c05180b70a4e17a203ac005089238f4081851f019a154c16682c307b60c3405481d702fa1e6a034c043000a38f415a8103036234dc00d80390686147c038820700d211dc0288259049a036c74483ff00c2153c16682c301261fdc28685730cee1804263807500ef1dfc3c183eb0f0101a60028039003601c428f80431c7a0ad408181b11a6e112406680b305ca0b0c034807b0aa6037c2f580db0126124c35c8d0b00ed01ee01c82b5020606c46d28315061a143426e80778ae61e1403ac13d02763af40f6809e80d3006c01c851f000a112406682cd008615cc33f86810cb2189c1ee80690aa6096417640698a3e02cc03880cd058638f415a8da5062a0c3428684dd0eca04f4097882c80872004002801b00720d0c021847700a2096403881f700d21d543e987b100f2030c10f40718c56016a034c259068615cc340862705460186251858c80a3147c03b855302be0fdc252805101821632021c51f089202cc71e81b100a207dc2b986770c121ed43f5822100f21d5a00dc0430036016601c89768087143c0028e3d056a040c13a80430017002c02c405b85020b2c356830e80b309d43dc875d0fea059403c8b06808706c413a89c90aea20ec26088fc805b27044e481ed1321006e00d80e10a42016a00dc50f0a4212e475684e08017001c3c488f5120e217c41480790515001e003884b110e262c12d81d318b5001e13089c8800b006c00286d300360014003802d03160adc71d838f001500b6067801b026e001200dc0050d2e001c002802d0036010c067405390da074c4ad404f81b203a4672401b80b20014003812300a61aa423481fd09ce006c05182e7009e0064109829280b3113c0038005031a034c2578e010cca0a4a029c469024e1bb2024c2830715010e29282ae800b001c0028d39031638ec0168283012a394c6d381c6807b06ac149401b811a1fa400d402d9a72062c15b8e3b050a0c0c1808061008e08b200dc047015d00164688007003600146e5803d0fba023a00dc8cd007a001c0028dcb017600b4084801a807b0014293803d1c7e07042ac8071063208d413480d4807b001c00285270ace372c466802d80fe00b2010c51103dd001646880070072001423a8ea9007a0a4c01087fd03de144425f81ab001900f623a8ea9050a0c7c0a24021800e001423a8ea90042394c18f8017005604541644021800e00e4002803d0a1211d475485230296051439282910b9e021434480d11bc60e5c1ce811702fe000a002c039000e00142b484bf0ffa13f46858e9f1d6e380c12a82e70b0205ba002c021000e00f4047888d0a1211cc74c8043009a0c742b986770cba1ba4002826101de04d426588d2800b00143e4404384ea04143e2403d8072029c13a815d0f8a233c40f846b1196014c42940218072001c2b384491b521484047400b812a37ba003c0070ad6002c01e839b004100f626f869105d60adc050836c8043233400580070ad603546fb802104aa198a011c51f0aa5008600580070ad603546fb825104aa18ac286807680170004005401d86820a4a005c00b000e008400e88e7097e1ff42d5401d8042239c00584b7000e15ac3fe862b030a007427e40218016001c2b58039097e1ff427e85ab0c56061400ec01d0042095417380a104f6008c21982528047070437d839d047500861aa869f097e15ac39c843d04f20bdc0e28132803b0d5431b400b8016239c003801d0016008a00ec00b000e007402188e6803b234404181428017001c01c800b003a0c24467401d801600e40038043119e020c03a400b8072001c005803d06122232005c01d0072002c0038261007a0c2405385091392214c08e8020807b00e4003856b007a010c1cd808e8087029c005403d803a00e400580070ad6102c041820f014e142442980219382074c465401d8f7a00e4003801d06121f1200ec0210f8215dc33f86590f8e0e943a9400b819e002c474800b000e0074011c30911a1007600588970042002c3e780070efa09d42b588d10826083c03482b50086012400e400b8042002c3e68e0d0c42235c4128895072a1dea005c021000e002c0118309007a222c40d8441111d00f613a850f0209008e010809c8017002c010c445000d0036006815d03f1002625f85250a2e069c05a40078002001c2b4800901fe198c067400d898e1442005c3ab0c4e1ebc3de87c703d21d4a004c007019e15a425f87fd0012131c27e40098de612fc2888154800f000406780070a4a00240058e23001a01ec010800100461df446f88d9118a22e444b83070c3e19540974023800e0024006800b00f6008c2b9867700b2000a011c021117a22cc31783230005008601080711c7d0036003800b0012003405386d3023d003600380090016029c00686d30079003600480070016029c2b98023001a19dc3bb83070da61dc2006c007001214940058e23014e008c2b986770c02) (q (ReplayFast.packedGroup 6 0x89411482c500720bc43a18d4f0b72045c035850d18d6328455481ed007d00360058005000e0a04148844505261a64006802500221a242b58431022a0534161858a801b0a04148856b0ac21a1401284b90d12045410c400b800e0014006800b0e2238f40dc8489082615ac14086991a6e00ec0178313022210fa005c00d0016001c00282810d32003c16386ad05c6004c26f84250a56092c05c82370102110c23b4013800a003c0318059000a003c03182811a6e0b2c00686ad026200ac00b800719f238fc16382e301d61a6430e81170a12110c292856b00060cfc009843f084e0b5c06b81d9046d004e1888518801f0014006820509b20162006c0050502001c2b580130826158400682cb025a13640078039058e0b340058e3d0362007434c871d05bd004e00284d900b2003e002800d000e1a5c14086990022016a006c005000e15ac29d800d1c2a38f2006c005000e003434c856b034e0a0428f83050b0e004428684bf003610f40ed400d800a003400981a7000e001414086990022003c25f85aa802312e401e400f800a38f4104800f001a0b0c16684d9000e15ac69b81a705021a642188439022a045c21a850f0ac203cc25c82e900061a2409e80cb002201b2009cd231c79004613a802d0eaa1d4429b875a801f36ac003400d9bee001a005c445000f001426c800505021a640068007052604a423481990596068c0a8820303c216442d18513096600a2003c0070022113a003c0070fde001469b8007001a11942128011000a1a6400781bf0372078416d800b0072004c140804d00061444200807d05c20ba403385a1022a045c02785f101fa161414b80328023001469b8013001600e40068007001e118c24080050502388c0dc81bf0d32007c0f082d900821424224880f045e36e416d8167015a000a003c00b0072004c00680050032003c0d88011000e0b3400ec9890042203a003c005003200342338d7f0016004c007803905b6203c75b827500721424003890a802304ac34c84810b1a0b8c14f801080330014009800f001a002c01c8019050206c4407801d058e0b344c480218dc6242c30f807a803b06c401a84791302262437187ab03ea242a00cc12b050212047118533006a0b1c171829b002300dc69b400b802600340028281001638d4292812d1c7a06fc021400b801a04dc00c844f0026004428f8275000a003400782b505b61204379850900160014008800d09021634166851f0de600640078d370026142400282d30502007413a82b505b6045408b85790cee1a043008627008a015c01040458132274a00cc00d002600640074011801a388c0084043800a1a3407b4013801e0704009800d000a0a046928699025a08fc021844f08ca17ca021c0130072003c0e080050d3200341408d25025a08fc17d82db0902388c23184db0a4e116c1bb8035058e09ac4078d3704ea00dc06e802c806b348c2c6402180420f7403b40218ec61d841f5875e8027001400781c5037a003434c80730a42004676d844e801f38f4002400d801a001414082930022003c2278d3708e60f7a008c005001e00340088de1004900460078005050200340088293004a004c227401b897e07bc27881da802734dc16987250d3211cc009809101a20cec00d8153011a029407c401b828e139a009c473022a0d1a007c005050200341498011001e004c169872508de06342248e01068e10742ef8689038e06942a68585058d003e0078da900b1003e002800d08de0a04149800f1b7211bc0c68152801f0014140800d052600442b3853305a61c9423786991a6e06347008347022e0cf400780030cca1a24068805d084d0046002801b001a0a0414981c10d3201242048011089d006e00685670a420162008c47302b60432006c011006a00840028011008615a40028e3d05b6003402d81a10036148c0e440218022008401ac3830e3e113a010c011004214c467d844f00221fbc010c0051c7a0044010803500b6068400d8da9089d00d60088035089e00860028e3d036234dc008873f08e2060c02d800306ba0684344809100360ccc0228da90a460eec08a80e7061e04f43cd85750f2d004600280110042010e30e8058804300442b480051c7a00841538eb70de614ec02d80bf1a45008600282db001a016c0d0802100370a040288388801b001416d8569050212dc0de8561003600340f7401b871201bc67c4011800a004400d8059040a04040f5401b800a0a040088e3f0a12006c02c4033809606dc646401b9c7a1c441408e3f040a38d429285b30d5a0b8c098802b0066026c13d81d9003500ce01582370722025c045801b814a0d84001807d084d004600d80051c7a01a40298043006611dc008890a806711240194043800a006c71e805300d2010c15a806108ee0044480405385023a8c1a1805b1a4a0684028c06f061d00ce0348043000a38f415a81030362006c14080510bda17ac0308d25061e04c40de8d27074e0d7c03282c705c60a6c03a8259125200cc03f805300f201c203fc84703a62062038c22310ee182c0e9864b07d625b2030c00500a238f408183430a3e01c412680db07fe064c2a7806101260b0c28681851a3601fc03ac78f0eda01d43d3407f827a04ec43481d312750146140805100fe0b1c356805b05c60a6c362407f9c7a0a0469281a11a46) (ReplayFast.packedGroup 5 0x7c00e8d1302d21eca008cd3b0009001e377800f000e001415d8001002e00640088013004e205c6a38844804f003c00282bb0ac6111c0008007003209d40088013018a005c013803310ba00bc01840338576001c6a382bb1a7a004c471403184b63242017c881069a21ca008c019000a003c013844b001225bc00388490022261a004c00f000a111c0044019800a0aec02f8018805b0cac01640238522046414281068033001415d8001001e1ca428580191a7a2392005c00b004500560028d3b050a34f408986170029005e002801705b6347a00ac0050ac6054c0a6858708d21c1a007c005057600142b1800105e6003c00a802b052a359c051802d9a6e00a2015c27f021e0aaa00ac005018e0052011c02d0e4d003e00287290a0a0bcc2b18035004600540074023889600da007c0050ac61ca4282803500560004019800f005e0f6c0118035006200e40c387f8806b00bc1ed8003011200141798563006900c600282f30ac600c401ac447018900c620f80050e5214142b18001006200ac01b8033006900e601783db000a158c00087290a0a00ac01b803300460ce40788dc5084a0c64085403784fe37141594035800a107c394850500620ce4294802f07b6154a019cd2f04a200a2018c02f07b60224001402f800a111c6978031005e03b469d4031800a27346978447058205dc35d817b0ba900be0028729139a34bc22382c102ee1aec2a382af000205ac08c402d936e07b4547402b8502347c07a8d4f0055001e00388111a7a1f32015c173064100a62b182c11ba2162200cc0050ac61494160868b0c3a19b42c4842b033e007c13740098ac6161c2c482bb03521ca428584bf001216a400c8d9d06b234dc0d68d2c804f009c00240138aca004a013cd3d115100962e680048043011c6dc81c6803f028c05082e6803b39a412880a104f5006e117827480333a7c68d85a8802f34bc39e82c0802b095c69740138a0215fa008c1b3010d003e2258004801b1134002400b802a009a003c571000b1bbc00286990502001c2b5800b09b2110c148829305b6003416582c7024a0b8c00787111c7e06e417482c505e210540f38743062600e42dc856b022a044408b80030a1a01ac21f8427101e31ac6418bc116ee2aa460d8cdb19b20b5c07180d70c9a070c0ce80e5006202f40ab8054801f001434c8281000e002c1488445004a00440f3800d0526110c08a811700060c84007855b086210cc2e286f30a12109c2598400801f079c1658125033615ac2b080d1012a0d1c2c084df06fe1462006c00700160014140829109b20a4c16d8443027215ac34c81a1001a08543888e3f040a))) (q (ReplayFast.packedGroup 2 0x400b8015052a001c2238563089606242c38d131b3a34641578469003600840e781db05a619a436589cd07ce002c06c40138006001400882bb002a0a542238729001e158c0098da709ba031408d401d8582001200cc005000200a2008c00505760004377802d00220a040038005057600040078d2f0582) (q (ReplayFast.packedGroup 1 0xaa000c6ef000a0aec00e800102f2008a000c0050576004437780150002008c00e4001801e001415d87290026142c00886ef0012000c69d82830aba) (ReplayFast.packedGroup 0 0x1a009400282bb0ac600040018d371ace028c00c4003818e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22451 : (runProg 6 (evenMask 217) (s22451,get4 s22451 0) p22451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h74 h76 h84 h90 h94 h100 h108 h119 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s22451 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5170 u45 45) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1054,(R Z6735 u74 74),Z1054,Z1054⟩,⟨(R Z2077 u100 100),Z7436,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3519⟩,⟨⟨Z289,Z5500,Z289,Z289⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6830,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u127 Z2430 127),(R (R Z7650 u28 28) u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3864⟩,⟨⟨Z493,(R Z5630 u45 45),Z493,Z493⟩,⟨(R (R Z1655 u94 94) u128 128),Z6985,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2694,(R Z4453 u53 53)⟩,⟨⟨(R Z780 u12 12),(R Z5848 u53 53),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1920,(R (R Z7156 u52 52) u74 74),Z1920,Z1920⟩,(R u126 Z3207 126),Z4980⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5228 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6755,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R Z7472 u52 52),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3616⟩,⟨⟨(R u71 Z320 71),(R (R Z5525 u29 29) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,Z6851,Z1368,Z1368⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7710 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R Z4068 u29 29)⟩,⟨⟨Z628,(R (R Z5681 u45 45) u100 100),Z628,Z628⟩,⟨Z1720,(R Z7030 u119 119),Z1720,Z1720⟩,(R u126 Z2803 126),Z4530⟩,⟨⟨(R u65 Z843 65),(R u61 Z6215 61),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1960,Z7219,Z1960,Z1960⟩,Z3339,(R Z5043 u53 53)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z6783 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2269 108),(R (R Z7529 u28 28) u52 52),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3672⟩,⟨⟨(R u7 Z337 7),(R (R Z5547 u29 29) u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,(R Z6890 u74 74),Z1485,Z1485⟩,⟨(R u121 Z2547 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4176 u53 53) u84 84)⟩,⟨⟨Z663,(R Z5705 u100 100),Z663,Z663⟩,⟨Z1763,(R Z7077 u74 74),Z1763,Z1763⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4674⟩,⟨⟨(R u90 Z908 90),(R u61 (R Z6443 u52 52) 61),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1987 7),(R Z7270 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R (R Z5104 u29 29) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5443 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1200,Z6806,Z1200,Z1200⟩,⟨(R Z2346 u125 125),(R Z7592 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3789⟩,⟨⟨(R u71 Z369 71),(R (R Z5577 u29 29) u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u127 Z1592 127),Z6939,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2607 u122 122),(R Z7815 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z4364⟩,⟨⟨(R u7 Z722 7),(R (R Z5764 u45 45) u53 53),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1817,(R Z7121 u74 74),Z1817,Z1817⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4926⟩,⟨⟨(R Z964 u84 84),(R Z6713 u74 74),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2041,Z7372,Z2041,Z2041⟩,Z3446,(R (R Z5132 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5179 u53 53) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1067,(R Z6741 u74 74),Z1067,Z1067⟩,⟨(R Z2082 u100 100),(R Z7446 u28 28),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3528⟩,⟨⟨Z294,(R (R Z5509 u29 29) u100 100),Z294,Z294⟩,⟨(R u121 Z1279 121),(R Z6837 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2439 127),(R Z7680 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3881⟩,⟨⟨(R u76 Z523 76),(R Z5647 u53 53),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1689 65),(R Z6993 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2714 u84 84),(R Z4478 u100 100)⟩,⟨⟨(R u76 Z795 76),(R Z5858 u53 53),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1928,(R Z7164 u74 74),Z1928,Z1928⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z4989⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z6762 u52 52),Z1108,Z1108⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7491 u28 28),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3620⟩,⟨⟨(R u71 Z325 71),(R (R Z5529 u29 29) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R Z6861 u52 52),Z1388,Z1388⟩,⟨(R u108 Z2487 108),(R Z7725 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R Z4090 u45 45)⟩,⟨⟨Z635,(R (R Z5685 u45 45) u100 100),Z635,Z635⟩,⟨Z1729,(R Z7048 u74 74),Z1729,Z1729⟩,(R u126 Z2812 126),Z4570⟩,⟨⟨(R u65 Z851 65),(R u61 Z6307 61),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,Z7240,Z1965,Z1965⟩,Z3355,(R Z5051 u53 53)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5307 u53 53),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z6787,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7546,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3708⟩,⟨⟨(R u7 Z341 7),(R (R Z5560 u29 29) u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6896 u74 74),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2560,(R Z7760 u28 28),Z2560,Z2560⟩,(R Z4200 u29 29)⟩,⟨⟨Z687,(R Z5721 u53 53),Z687,Z687⟩,⟨Z1770,(R Z7088 u74 74),Z1770,Z1770⟩,Z2917,Z4698⟩,⟨⟨Z917,(R u61 (R Z6527 u52 52) 61),Z917,Z917⟩,⟨(R u7 Z1995 7),Z7278,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3415,(R (R Z5109 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5452 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1212,Z6810,Z1212,Z1212⟩,⟨(R u126 Z2384 126),Z7609,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3823⟩,⟨⟨(R u1 Z398 1),(R Z5584 u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z6944 u52 52),Z1606,Z1606⟩,⟨Z2613,(R Z7830 u52 52),Z2613,Z2613⟩,(R Z4384 u29 29)⟩,⟨⟨(R u71 Z739 71),Z5777,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R (R Z7130 u28 28) u74 74),Z1831,Z1831⟩,(R u127 (R u121 Z3055 121) 127),Z4935⟩,⟨⟨Z971,Z6718,Z971,Z971⟩,⟨Z2048,Z7399,Z2048,Z2048⟩,Z3471,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5190 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1074,(R (R Z6746 u52 52) u74 74),Z1074,Z1074⟩,⟨(R u121 Z2119 121),Z7454,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3572⟩,⟨⟨(R u7 Z306 7),(R Z5515 u29 29),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z6841 u28 28),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u127 Z2446 127),(R Z7690 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3923⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5657 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u65 Z1698 65),Z7006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2718 u84 84) u100 100),(R Z4486 u100 100)⟩,⟨⟨(R u76 Z801 76),(R u61 (R Z6023 u52 52) 61),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1951,Z7180,Z1951,Z1951⟩,Z3317,(R Z5008 u53 53)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5254 u53 53) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R Z6769 u28 28),Z1118,Z1118⟩,⟨(R u108 Z2216 108),(R Z7512 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3647⟩,⟨⟨(R u71 Z329 71),(R Z5535 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6872 u52 52),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2495,(R Z7741 u28 28),Z2495,Z2495⟩,(R Z4130 u84 84)⟩,⟨⟨Z647,(R Z5693 u100 100),Z647,Z647⟩,⟨Z1755,(R Z7060 u74 74),Z1755,Z1755⟩,(R u126 Z2818 126),Z4594⟩,⟨⟨Z864,(R u61 (R Z6343 u52 52) 61),Z864,Z864⟩,⟨Z1971,(R Z7249 u28 28),Z1971,Z1971⟩,Z3373,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5421 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6792 u119 119),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2323,(R Z7559 u52 52),Z2323,Z2323⟩,Z3756⟩,⟨⟨(R u71 Z361 71),(R (R Z5564 u29 29) u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1559,Z6919,Z1559,Z1559⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7773,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4322 u100 100)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5734 u53 53),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1791,(R Z7099 u74 74),Z1791,Z1791⟩,(R (R Z2926 u119 119) u128 128),(R Z4904 u84 84)⟩,⟨⟨Z924,(R u61 Z6611 61),Z924,Z924⟩,⟨(R u71 Z2010 71),(R Z7297 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3424,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5477 u53 53),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,Z6815,Z1228,Z1228⟩,⟨(R u126 Z2391 126),Z7615,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3830⟩,⟨⟨(R u65 Z431 65),(R Z5596 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6954,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2642,(R Z4400 u29 29)⟩,⟨⟨(R u71 Z746 71),(R (R Z5819 u45 45) u53 53),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,(R Z7146 u74 74),Z1902,Z1902⟩,Z3071,(R Z4968 u29 29)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6725,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2054,Z7406,Z2054,Z2054⟩,Z3491,(R (R Z5144 u53 53) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z6750,Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z7465,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3611⟩,⟨⟨(R u7 Z316 7),(R (R Z5521 u29 29) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,(R (R Z6846 u28 28) u52 52),Z1358,Z1358⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7705,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R Z3943 u45 45)⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R (R Z5664 u45 45) u100 100),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R u65 Z1704 65),Z7017,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2769 u119 119) u125 125),(R Z4502 u100 100)⟩,⟨⟨(R u1 Z814 1),(R u61 (R Z6063 u28 28) 61),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,Z7197,Z1955,Z1955⟩,Z3326,(R (R Z5032 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u94 94),Z6779,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2222 108),(R Z7520 u52 52),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3663⟩,⟨⟨(R u71 Z333 71),(R Z5540 u29 29),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1433 90),(R Z6877 u119 119),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2538 121),(R (R Z7747 u28 28) u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4154 u84 84)⟩,⟨⟨Z652,(R (R Z5698 u53 53) u100 100),Z652,Z652⟩,⟨(R Z1759 u100 100),(R Z7069 u74 74),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2849 u53 53) u63 63),Z4650⟩,⟨⟨(R u90 Z895 90),(R u61 Z6415 61),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1975,Z7265,Z1975,Z1975⟩,Z3382,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5431 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z6797,Z1182,Z1182⟩,⟨Z2336,Z7583,Z2336,Z2336⟩,Z3762⟩,⟨⟨(R u71 Z365 71),(R Z5570 u29 29),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u127 Z1583 127),Z6933,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2598,(R Z7801 u52 52),Z2598,Z2598⟩,(R Z4354 u53 53)⟩,⟨⟨(R u7 Z713 7),(R Z5743 u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u100 100),(R (R Z7105 u52 52) u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2957 121),(R (R Z4917 u53 53) u84 84)⟩,⟨⟨Z932,(R u61 Z6679 61),Z932,Z932⟩,⟨(R u71 Z2021 71),Z7325,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3430,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5490 u53 53),Z267,Z267⟩,⟨Z1232,Z6821,Z1232,Z1232⟩,⟨Z2401,(R Z7625 u52 52),Z2401,Z2401⟩,Z3860⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5621 u53 53),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1638,Z6966,Z1638,Z1638⟩,(R Z2661 u119 119),(R Z4412 u29 29)⟩,⟨⟨Z758,(R Z5839 u53 53),Z758,Z758⟩,⟨Z1909,(R (R Z7151 u74 74) u119 119),Z1909,Z1909⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4975 u29 29) u53 53)⟩,⟨⟨(R Z1044 u29 29),(R Z6730 u119 119),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2070,Z7418,Z2070,Z2070⟩,Z3505,(R (R Z5153 u53 53) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5174 u53 53) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1056,(R Z6737 u74 74),Z1056,Z1056⟩,⟨(R Z2078 u100 100),Z7439,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3521⟩,⟨⟨Z290,(R Z5503 u53 53),Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6831,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u127 Z2433 127),(R Z7665 u52 52),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3866⟩,⟨⟨(R Z514 u12 12),(R Z5634 u53 53),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6987,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2697,(R Z4455 u53 53)⟩,⟨⟨(R Z783 u12 12),Z5850,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1921,(R (R Z7157 u74 74) u119 119),Z1921,Z1921⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4981⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5231 u29 29) u53 53),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6756,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z7474,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,Z3617⟩,⟨⟨(R u71 Z321 71),(R (R Z5526 u29 29) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,Z6857,Z1374,Z1374⟩,⟨(R u108 Z2481 108),Z7713,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R Z4074 u100 100)⟩,⟨⟨Z629,(R (R Z5682 u45 45) u100 100),Z629,Z629⟩,⟨Z1723,(R Z7034 u52 52),Z1723,Z1723⟩,(R u126 Z2806 126),Z4534⟩,⟨⟨(R u65 Z845 65),(R u61 (R Z6227 u52 52) 61),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,Z7220,Z1961,Z1961⟩,Z3351,Z5045⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5299 u53 53),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),Z6784,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7532,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3689⟩,⟨⟨(R u7 Z338 7),(R Z5548 u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1487,(R Z6893 u74 74),Z1487,Z1487⟩,⟨(R u121 Z2548 121),(R (R Z7753 u28 28) u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4178 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5710,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),(R Z7079 u74 74),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4676⟩,⟨⟨Z909,(R (R u61 Z6447 61) u119 119),Z909,Z909⟩,⟨(R u7 Z1990 7),Z7273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R (R Z5105 u29 29) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5446 u45 45) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1205,Z6807,Z1205,Z1205⟩,⟨(R u126 Z2377 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3818⟩,⟨⟨(R u71 Z370 71),(R Z5578 u29 29),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u127 Z1594 127),Z6940,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2608 u122 122),(R (R Z7817 u52 52) u119 119),(R Z2608 u122 122),(R Z2608 u122 122)⟩,(R Z4372 u29 29)⟩,⟨⟨(R u7 Z723 7),Z5768,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z7122 u74 74),Z1819,Z1819⟩,(R u127 (R u121 Z3045 121) 127),Z4927⟩,⟨⟨(R Z967 u84 84),Z6714,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2042,Z7378,Z2042,Z2042⟩,Z3452,(R (R Z5133 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5185 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1070,(R Z6742 u74 74),Z1070,Z1070⟩,⟨(R u121 Z2112 121),(R Z7448 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3530⟩,⟨⟨Z295,(R Z5510 u29 29),Z295,Z295⟩,⟨(R u121 Z1280 121),(R Z6838 u119 119),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2441 127),(R (R Z7687 u52 52) u119 119),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3899⟩,⟨⟨Z545,(R Z5648 u53 53),Z545,Z545⟩,⟨(R u65 Z1692 65),(R Z6994 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2715 u84 84) u100 100),(R (R Z4481 u45 45) u100 100)⟩,⟨⟨(R u76 Z796 76),Z5866,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1931,(R (R Z7165 u52 52) u74 74),Z1931,Z1931⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z4994 u45 45) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5250 u45 45) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,(R Z6763 u119 119),Z1109,Z1109⟩,⟨Z2189,Z7494,Z2189,Z2189⟩,Z3642⟩,⟨⟨(R u71 Z326 71),(R (R Z5530 u29 29) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R Z6862 u119 119),Z1391,Z1391⟩,⟨Z2489,(R Z7734 u28 28),Z2489,Z2489⟩,Z4094⟩,⟨⟨Z641,(R Z5687 u100 100),Z641,Z641⟩,⟨Z1743,(R Z7050 u74 74),Z1743,Z1743⟩,(R u126 Z2813 126),(R Z4576 u53 53)⟩,⟨⟨(R u65 Z853 65),(R u61 (R Z6311 u28 28) 61),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z7241,Z1966,Z1966⟩,Z3357,(R Z5052 u53 53)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5310,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z6788,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7547,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3710⟩,⟨⟨(R u7 Z342 7),(R (R Z5561 u29 29) u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6898 u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z7761 u28 28) u52 52),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4206 u100 100)⟩,⟨⟨Z693,(R (R Z5728 u45 45) u53 53),Z693,Z693⟩,⟨Z1771,(R Z7090 u74 74),Z1771,Z1771⟩,Z2920,Z4704⟩,⟨⟨Z918,(R u61 (R Z6539 u28 28) 61),Z918,Z918⟩,⟨(R u7 Z1996 7),(R Z7285 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3417,(R (R (R Z5111 u29 29) u53 53) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5460 u53 53),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1217,Z6811,Z1217,Z1217⟩,⟨(R u126 Z2386 126),(R Z7610 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3824⟩,⟨⟨(R u65 Z424 65),(R (R Z5590 u45 45) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,(R Z6945 u119 119),Z1614,Z1614⟩,⟨Z2632,(R Z7835 u52 52),Z2632,Z2632⟩,(R (R Z4392 u29 29) u45 45)⟩,⟨⟨(R u71 Z740 71),(R Z5779 u53 53),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z7132 u28 28) u74 74),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4962 u53 53)⟩,⟨⟨Z973,Z6720,Z973,Z973⟩,⟨Z2049,Z7400,Z2049,Z2049⟩,Z3472,(R (R Z5140 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5210 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,(R (R Z6747 u74 74) u119 119),Z1075,Z1075⟩,⟨(R u121 Z2121 121),(R Z7459 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3575⟩,⟨⟨(R u7 Z309 7),(R (R Z5517 u29 29) u53 53),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z6842 u28 28),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2449,(R Z7692 u28 28),Z2449,Z2449⟩,(R Z3927 u100 100)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5658 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u65 Z1700 65),Z7009,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2764,(R Z4490 u100 100)⟩,⟨⟨(R u76 Z802 76),(R (R u61 Z6031 61) u74 74),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1952,Z7181,Z1952,Z1952⟩,Z3319,(R Z5017 u53 53)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5256 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z6771,Z1121,Z1121⟩,⟨(R u108 Z2217 108),Z7514,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3649⟩,⟨⟨(R u71 Z330 71),(R Z5536 u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1424 90),(R Z6873 u119 119),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2498 108),(R Z7743 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R (R Z4136 u29 29) u84 84)⟩,⟨⟨Z649,(R (R Z5694 u53 53) u100 100),Z649,Z649⟩,⟨Z1756,(R Z7061 u74 74),Z1756,Z1756⟩,Z2821,Z4610⟩,⟨⟨Z877,(R (R u61 Z6347 61) u119 119),Z877,Z877⟩,⟨Z1972,(R Z7250 u28 28),Z1972,Z1972⟩,Z3375,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5423 u29 29) u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z6793,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2325,(R Z7578 u28 28),Z2325,Z2325⟩,Z3757⟩,⟨⟨(R u71 Z362 71),(R Z5566 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1574 u29 29),Z6924,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2589,Z7777,Z2589,Z2589⟩,Z4334⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5736,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1802,(R Z7100 u74 74),Z1802,Z1802⟩,(R (R Z2928 u119 119) u128 128),(R (R Z4907 u29 29) u84 84)⟩,⟨⟨Z926,(R u61 (R Z6623 u52 52) 61),Z926,Z926⟩,⟨(R u71 Z2012 71),Z7299,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3425,(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5478,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z6816 u52 52),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),(R Z7616 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3854⟩,⟨⟨(R Z436 u74 74),(R Z5604 u53 53),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6960,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2647,(R Z4404 u29 29)⟩,⟨⟨(R u71 Z748 71),(R (R Z5824 u45 45) u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1903,(R Z7147 u74 74),Z1903,Z1903⟩,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4971 u29 29) u45 45)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6726,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2058,Z7412,Z2058,Z2058⟩,Z3495,(R Z5145 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5222 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z6751,Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z7466 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3612⟩,⟨⟨(R u7 Z317 7),(R (R Z5522 u29 29) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z6847 u28 28) u119 119),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7706,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3947⟩,⟨⟨Z599,(R (R Z5668 u53 53) u100 100),Z599,Z599⟩,⟨Z1706,Z7019,Z1706,Z1706⟩,(R Z2770 u125 125),(R Z4506 u100 100)⟩,⟨⟨(R u1 Z817 1),(R u61 Z6075 61),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1956,(R Z7200 u52 52),Z1956,Z1956⟩,Z3328,(R Z5034 u45 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5286 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),Z6780,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 Z2224 108),(R Z7523 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3665⟩,⟨⟨Z334,(R (R Z5543 u29 29) u45 45),Z334,Z334⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z6881 u52 52),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2541 121),(R Z7748 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4162 u84 84)⟩,⟨⟨Z653,(R Z5700 u100 100),Z653,Z653⟩,⟨(R Z1760 u100 100),(R (R Z7072 u28 28) u74 74),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2850 u63 63),Z4654⟩,⟨⟨Z897,(R u61 Z6419 61),Z897,Z897⟩,⟨Z1976,Z7266,Z1976,Z1976⟩,Z3384,(R (R Z5098 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5439 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,Z6800,Z1193,Z1193⟩,⟨(R Z2342 u125 125),(R Z7586 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3763⟩,⟨⟨(R u71 Z366 71),(R (R Z5573 u29 29) u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u127 Z1586 127),Z6935,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2599,(R Z7806 u52 52),Z2599,Z2599⟩,(R Z4355 u53 53)⟩,⟨⟨(R u7 Z714 7),Z5745,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u100 100),(R (R Z7106 u74 74) u119 119),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2961 121),(R Z4918 u84 84)⟩,⟨⟨Z935,(R u61 (R Z6683 u52 52) 61),Z935,Z935⟩,⟨Z2030,(R Z7355 u28 28),Z2030,Z2030⟩,Z3441,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨Z268,Z5492,Z268,Z268⟩,⟨(R Z1233 u84 84),Z6823,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2406,Z7636,Z2406,Z2406⟩,Z3861⟩,⟨⟨(R Z462 u12 12),Z5623,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1640,(R Z6969 u52 52),Z1640,Z1640⟩,(R Z2664 u119 119),(R Z4416 u29 29)⟩,⟨⟨Z761,(R Z5843 u53 53),Z761,Z761⟩,⟨Z1911,(R Z7152 u74 74),Z1911,Z1911⟩,(R u108 Z3105 108),(R Z4976 u29 29)⟩,⟨⟨(R Z1046 u53 53),(R Z6731 u74 74),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2071,(R Z7421 u52 52),Z2071,Z2071⟩,Z3510,(R Z5163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5175 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1058,(R (R Z6738 u28 28) u74 74),Z1058,Z1058⟩,⟨(R Z2079 u100 100),(R Z7442 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3522⟩,⟨⟨Z291,(R Z5504 u53 53),Z291,Z291⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6833,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u127 Z2435 127),Z7668,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3868⟩,⟨⟨(R Z515 u12 12),(R Z5639 u53 53),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1663 1),Z6989,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2703,(R Z4470 u100 100)⟩,⟨⟨(R Z784 u12 12),(R Z5853 u53 53),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1923,(R Z7158 u74 74),Z1923,Z1923⟩,(R u127 Z3256 127),(R Z4983 u45 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5232 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z6758,Z1103,Z1103⟩,⟨(R u108 Z2164 108),(R Z7481 u52 52),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3618⟩,⟨⟨(R u71 Z322 71),(R (R Z5527 u29 29) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,Z6858,Z1378,Z1378⟩,⟨Z2482,Z7715,Z2482,Z2482⟩,Z4082⟩,⟨⟨Z631,(R (R (R Z5683 u45 45) u53 53) u100 100),Z631,Z631⟩,⟨Z1724,(R Z7045 u74 74),Z1724,Z1724⟩,(R u126 Z2807 126),Z4542⟩,⟨⟨(R u65 Z847 65),(R u61 (R Z6255 u28 28) 61),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,Z7222,Z1962,Z1962⟩,Z3352,(R Z5047 u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5304,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z6785,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7539,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3696⟩,⟨⟨(R u7 Z339 7),(R Z5549 u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1490,(R Z6894 u74 74),Z1490,Z1490⟩,⟨(R u121 Z2550 121),(R Z7754 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5713 u53 53),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1767,(R Z7082 u74 74),Z1767,Z1767⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4680 u53 53)⟩,⟨⟨(R u90 Z910 90),(R u61 (R Z6455 u28 28) 61),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),Z7275,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3412,(R (R (R Z5107 u29 29) u45 45) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5448 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1206,(R Z6808 u28 28),Z1206,Z1206⟩,⟨(R u126 Z2380 126),Z7605,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3820⟩,⟨⟨(R u1 Z389 1),(R (R Z5581 u29 29) u53 53),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 Z1595 127),Z6941,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2611 u122 122),(R Z7825 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R (R Z4374 u29 29) u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5770 u53 53),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z7123 u74 74),Z1822,Z1822⟩,(R u121 Z3046 121),(R Z4929 u45 45)⟩,⟨⟨(R Z968 u84 84),Z6715,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2044,Z7380,Z2044,Z2044⟩,Z3469,(R (R (R Z5134 u53 53) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5187 u53 53) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1072,(R Z6743 u74 74),Z1072,Z1072⟩,⟨(R u121 Z2115 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3534⟩,⟨⟨Z296,(R (R Z5513 u29 29) u45 45),Z296,Z296⟩,⟨(R u90 Z1316 90),(R Z6839 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u127 Z2443 127),(R Z7688 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5650,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u65 Z1694 65),(R Z6996 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2716 u84 84) u100 100),(R (R Z4483 u45 45) u100 100)⟩,⟨⟨(R u76 Z797 76),(R (R u61 Z5959 61) u74 74),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1937,(R (R Z7166 u74 74) u119 119),Z1937,Z1937⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R Z4998 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5251 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z6764,Z1114,Z1114⟩,⟨Z2207,Z7496,Z2207,Z2207⟩,Z3644⟩,⟨⟨(R u71 Z327 71),(R Z5532 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,(R Z6867 u52 52),Z1392,Z1392⟩,⟨(R u108 Z2491 108),(R Z7736 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z4102⟩,⟨⟨Z644,(R (R Z5689 u53 53) u100 100),Z644,Z644⟩,⟨Z1744,(R (R Z7051 u52 52) u74 74),Z1744,Z1744⟩,(R u126 Z2815 126),Z4578⟩,⟨⟨(R u65 Z854 65),(R u61 Z6323 61),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,Z7243,Z1968,Z1968⟩,Z3359,Z5054⟩⟩,⟨⟨⟨Z88,(R (R Z5419 u29 29) u100 100),Z88,Z88⟩,⟨(R u71 Z1158 71),Z6790,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7549,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3713⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z6909,Z1553,Z1553⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z7762 u28 28) u119 119),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4237 u53 53)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5729 u45 45),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1773,(R Z7092 u74 74),Z1773,Z1773⟩,Z2923,(R Z4710 u53 53)⟩,⟨⟨Z919,(R u61 (R Z6551 u28 28) 61),Z919,Z919⟩,⟨(R u7 Z1997 7),Z7293,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3418,(R (R Z5112 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5462,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,Z6812,Z1223,Z1223⟩,⟨(R u126 Z2388 126),(R Z7611 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3825⟩,⟨⟨(R u65 Z427 65),(R Z5593 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6948,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z4394 u29 29)⟩,⟨⟨(R u71 Z742 71),Z5781,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z7138 u74 74),Z1871,Z1871⟩,(R u127 (R u121 Z3057 121) 127),Z4964⟩,⟨⟨Z976,(R Z6721 u28 28),Z976,Z976⟩,⟨Z2050,Z7402,Z2050,Z2050⟩,Z3473,(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5218 u53 53),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z6748,Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z7461,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3579⟩,⟨⟨(R u7 Z314 7),(R Z5518 u29 29),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z6843 u28 28),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2454,(R (R Z7695 u28 28) u52 52),Z2454,Z2454⟩,Z3931⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5659 u53 53) u100 100),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u65 Z1701 65),Z7011,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2766 u119 119) u125 125),(R Z4494 u100 100)⟩,⟨⟨(R u76 Z803 76),(R u61 Z6051 61),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1953,Z7183,Z1953,Z1953⟩,Z3321,Z5019⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5264 u53 53),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u94 94),Z6773,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 Z2220 108),Z7515,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3656⟩,⟨⟨(R u71 Z331 71),(R (R Z5538 u29 29) u53 53),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1426 76),Z6875,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2504 u128 128),(R Z7745 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z650,(R Z5695 u100 100),Z650,Z650⟩,⟨Z1757,(R Z7063 u74 74),Z1757,Z1757⟩,Z2831,(R Z4630 u45 45)⟩,⟨⟨Z887,(R u61 Z6407 61),Z887,Z887⟩,⟨Z1973,(R Z7252 u28 28),Z1973,Z1973⟩,Z3378,(R (R Z5065 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5425 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z6795,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2330,Z7580,Z2330,Z2330⟩,Z3759⟩,⟨⟨(R u71 Z363 71),(R (R Z5568 u29 29) u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1577 u29 29) u63 63),Z6925,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2590,(R Z7780 u52 52),Z2590,Z2590⟩,Z4342⟩,⟨⟨(R u7 Z707 7),(R Z5739 u53 53),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z7102 u74 74),Z1805,Z1805⟩,(R u121 Z2955 121),(R Z4908 u84 84)⟩,⟨⟨Z928,(R u61 Z6635 61),Z928,Z928⟩,⟨(R u71 Z2016 71),Z7300,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3427,(R (R Z5119 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5484 u45 45) u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u84 84),(R Z6817 u119 119),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 Z2394 126),Z7618,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3858⟩,⟨⟨Z447,Z5606,Z447,Z447⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6963,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2649,(R (R Z4405 u29 29) u53 53)⟩,⟨⟨(R u71 Z749 71),(R (R Z5832 u45 45) u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,(R Z7149 u74 74),Z1905,Z1905⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4972 u29 29)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6728,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2059,Z7415,Z2059,Z2059⟩,Z3498,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5223 u29 29) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6753,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2131,(R Z7467 u119 119),Z2131,Z2131⟩,Z3613⟩,⟨⟨(R u71 Z318 71),(R (R Z5523 u29 29) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6848,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7707,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3963⟩,⟨⟨(R Z621 u45 45),(R Z5670 u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1712,(R Z7020 u52 52),Z1712,Z1712⟩,(R (R Z2771 u119 119) u125 125),Z4514⟩,⟨⟨(R u1 Z823 1),(R u61 (R Z6095 u52 52) 61),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,Z7208,Z1957,Z1957⟩,Z3335,(R Z5038 u53 53)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5288 u45 45) u53 53),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z6781,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2226,(R Z7524 u28 28),Z2226,Z2226⟩,Z3668⟩,⟨⟨(R u7 Z335 7),(R Z5545 u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1439 76),(R (R Z6883 u52 52) u119 119),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),(R Z7749 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4166 u84 84)⟩,⟨⟨Z654,(R (R Z5702 u53 53) u100 100),Z654,Z654⟩,⟨(R Z1761 u100 100),(R Z7074 u74 74),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2878,Z4662⟩,⟨⟨(R u90 Z899 90),(R u61 Z6423 61),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1984 7),Z7267,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,(R (R Z5102 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5440,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1195,Z6801,Z1195,Z1195⟩,⟨(R Z2344 u125 125),(R Z7589 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3776⟩,⟨⟨(R u71 Z367 71),(R Z5574 u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u127 Z1588 127),(R Z6936 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2602,Z7809,Z2602,Z2602⟩,(R Z4356 u53 53)⟩,⟨⟨(R u7 Z716 7),(R Z5747 u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u100 100),(R Z7111 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2962 121),(R Z4919 u84 84)⟩,⟨⟨Z938,(R u61 (R Z6703 u52 52) 61),Z938,Z938⟩,⟨Z2035,(R Z7357 u28 28),Z2035,Z2035⟩,Z3443,(R (R Z5128 u84 84) u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5495 u53 53),Z269,Z269⟩,⟨(R Z1234 u84 84),Z6824,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2423 u45 45),(R Z7645 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3862⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5626 u45 45),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1649,(R Z6982 u28 28),Z1649,Z1649⟩,(R Z2665 u119 119),(R Z4422 u100 100)⟩,⟨⟨Z774,Z5845,Z774,Z774⟩,⟨Z1914,(R Z7153 u74 74),Z1914,Z1914⟩,(R u108 Z3117 108),(R Z4977 u29 29)⟩,⟨⟨(R (R Z1049 u29 29) u53 53),(R Z6732 u74 74),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z2072,(R Z7432 u52 52),Z2072,Z2072⟩,Z3512,(R (R Z5166 u45 45) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5176 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1064,(R Z6740 u74 74),Z1064,Z1064⟩,⟨(R Z2081 u100 100),(R Z7445 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3524⟩,⟨⟨Z293,Z5506,Z293,Z293⟩,⟨(R u121 Z1274 121),Z6834,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z2437 127),(R Z7672 u119 119),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3875⟩,⟨⟨(R Z518 u12 12),Z5645,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1672 1),(R Z6990 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2713 u100 100),(R Z4474 u100 100)⟩,⟨⟨(R u76 Z785 76),(R Z5857 u53 53),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1924,(R Z7160 u74 74),Z1924,Z1924⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z4987 u53 53)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5243 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z6759,Z1105,Z1105⟩,⟨(R u108 Z2173 108),Z7490,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3619⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5528 u29 29) u53 53) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,Z6860,Z1379,Z1379⟩,⟨(R u108 Z2485 108),(R Z7716 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z4086⟩,⟨⟨Z632,(R (R Z5684 u45 45) u100 100),Z632,Z632⟩,⟨Z1726,(R Z7046 u74 74),Z1726,Z1726⟩,(R u126 Z2809 126),Z4566⟩,⟨⟨(R u65 Z849 65),(R u61 Z6299 61),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z7238 u28 28),Z1963,Z1963⟩,Z3353,Z5049⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5305,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z6786,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7541,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3707⟩,⟨⟨(R u7 Z340 7),(R (R Z5559 u29 29) u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6895 u74 74),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4184 u84 84)⟩,⟨⟨Z680,Z5715,Z680,Z680⟩,⟨Z1768,(R Z7084 u74 74),Z1768,Z1768⟩,Z2916,(R Z4696 u53 53)⟩,⟨⟨(R Z913 u84 84),(R u61 (R Z6495 u28 28) 61),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R Z7276 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3413,(R (R Z5108 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5450 u53 53) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1207,Z6809,Z1207,Z1207⟩,⟨(R u126 Z2382 126),Z7607,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3821⟩,⟨⟨(R u1 Z392 1),(R (R Z5582 u29 29) u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1600,Z6943,Z1600,Z1600⟩,⟨(R Z2612 u122 122),(R Z7826 u119 119),(R Z2612 u122 122),(R Z2612 u122 122)⟩,(R (R Z4376 u29 29) u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z5775 u53 53),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,(R (R Z7126 u52 52) u74 74),Z1825,Z1825⟩,(R u121 Z3048 121),(R Z4933 u53 53)⟩,⟨⟨Z969,Z6716,Z969,Z969⟩,⟨Z2047,Z7398,Z2047,Z2047⟩,Z3470,(R (R Z5136 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5188 u53 53) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1073,(R Z6745 u74 74),Z1073,Z1073⟩,⟨(R u121 Z2117 121),(R (R Z7452 u28 28) u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3550⟩,⟨⟨Z298,(R Z5514 u29 29),Z298,Z298⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6840 u28 28),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u127 Z2444 127),(R Z7689 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3915⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5655 u45 45) u100 100),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u65 Z1695 65),(R (R Z6999 u28 28) u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2717 u84 84) u100 100),(R (R Z4484 u45 45) u100 100)⟩,⟨⟨Z798,(R u61 Z6003 61),Z798,Z798⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7170 u52 52) u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5253 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z6766,Z1115,Z1115⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z7499 u52 52),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,Z3645⟩,⟨⟨(R u71 Z328 71),(R (R Z5534 u29 29) u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1393,Z6869,Z1393,Z1393⟩,⟨(R u108 Z2493 108),(R (R Z7739 u28 28) u52 52),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4114⟩,⟨⟨Z646,(R Z5691 u100 100),Z646,Z646⟩,⟨Z1746,(R Z7055 u74 74),Z1746,Z1746⟩,(R u126 Z2816 126),(R Z4590 u45 45)⟩,⟨⟨(R u65 Z856 65),(R u61 Z6331 61),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,(R Z7246 u52 52),Z1969,Z1969⟩,Z3372,(R (R Z5059 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5420 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6791 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7550 u52 52),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3716⟩,⟨⟨(R u7 Z344 7),(R (R Z5563 u29 29) u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1558,Z6912,Z1558,Z1558⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7769,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R Z4316 u29 29)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5732,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1788,(R Z7096 u74 74),Z1788,Z1788⟩,(R (R Z2925 u119 119) u128 128),Z4722⟩,⟨⟨Z922,(R u61 (R (R Z6563 u28 28) u52 52) 61),Z922,Z922⟩,⟨(R u71 Z2007 71),Z7294,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3422,(R (R Z5113 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5469 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,Z6813,Z1224,Z1224⟩,⟨(R u126 Z2390 126),Z7613,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3829⟩,⟨⟨(R u65 Z430 65),(R (R Z5594 u53 53) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6952,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z4396 u29 29)⟩,⟨⟨(R u71 Z745 71),(R Z5783 u53 53),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1893 u45 45),(R Z7145 u74 74),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z3058 121),(R (R Z4967 u29 29) u100 100)⟩,⟨⟨Z982,Z6723,Z982,Z982⟩,⟨Z2052,Z7404,Z2052,Z2052⟩,Z3489,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5219,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z6749,Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z7463,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3610⟩,⟨⟨(R u7 Z315 7),(R Z5519 u29 29),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z6845 u28 28),Z1341,Z1341⟩,⟨Z2463,Z7698,Z2463,Z2463⟩,Z3939⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5661 u100 100),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u65 Z1703 65),(R Z7014 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2767 u119 119) u125 125),(R (R Z4498 u53 53) u100 100)⟩,⟨⟨Z808,(R u61 Z6059 61),Z808,Z808⟩,⟨Z1954,Z7194,Z1954,Z1954⟩,Z3323,(R Z5030 u45 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5273 u53 53),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),Z6774,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2221 108),Z7517,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3661⟩,⟨⟨(R u71 Z332 71),(R Z5539 u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z6876 u52 52),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2535 121),(R (R Z7746 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4150 u84 84)⟩,⟨⟨Z651,(R Z5696 u100 100),Z651,Z651⟩,⟨Z1758,(R Z7065 u74 74),Z1758,Z1758⟩,(R Z2848 u53 53),(R (R Z4634 u45 45) u53 53)⟩,⟨⟨(R Z888 u26 26),(R u61 (R Z6411 u28 28) 61),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1974,(R (R Z7255 u28 28) u52 52),Z1974,Z1974⟩,Z3380,(R (R Z5069 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5427 u29 29) u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),(R Z6796 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,Z7581,Z2332,Z2332⟩,Z3760⟩,⟨⟨(R u71 Z364 71),(R Z5569 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6932,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2596,Z7800,Z2596,Z2596⟩,(R Z4353 u53 53)⟩,⟨⟨(R u7 Z710 7),Z5741,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1808,(R Z7104 u74 74),Z1808,Z1808⟩,(R u121 Z2956 121),(R (R Z4913 u45 45) u84 84)⟩,⟨⟨Z930,(R u61 (R Z6647 u52 52) 61),Z930,Z930⟩,⟨(R u71 Z2018 71),(R Z7305 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3428,(R (R Z5123 u53 53) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5486 u45 45),Z247,Z247⟩,⟨(R Z1231 u84 84),Z6818,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2396,(R Z7621 u52 52),Z2396,Z2396⟩,Z3859⟩,⟨⟨Z458,(R Z5613 u53 53),Z458,Z458⟩,⟨Z1637,Z6964,Z1637,Z1637⟩,(R Z2660 u119 119),(R (R Z4408 u29 29) u53 53)⟩,⟨⟨(R u71 Z751 71),(R (R Z5833 u45 45) u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1908,(R (R Z7150 u52 52) u74 74),Z1908,Z1908⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4973 u29 29)⟩,⟨⟨Z1023,(R Z6729 u52 52),Z1023,Z1023⟩,⟨Z2064,Z7416,Z2064,Z2064⟩,Z3501,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5227 u29 29) u45 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6754 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2136,Z7471,Z2136,Z2136⟩,Z3615⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5524 u29 29) u45 45) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1367 u25 25) u59 59),Z6850,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7709,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,(R Z4050 u84 84)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5680 u45 45) u100 100),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1714,(R Z7029 u52 52),Z1714,Z1714⟩,(R u126 Z2800 126),Z4526⟩,⟨⟨(R u65 Z840 65),(R u61 (R Z6195 u28 28) 61),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1959,Z7210,Z1959,Z1959⟩,Z3337,Z5040⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5294 u53 53),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z6782,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,(R Z7526 u28 28),Z2241,Z2241⟩,Z3670⟩,⟨⟨(R u7 Z336 7),(R Z5546 u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1484,(R Z6888 u74 74),Z1484,Z1484⟩,⟨(R u121 Z2544 121),(R Z7751 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z657,(R (R Z5703 u53 53) u100 100),Z657,Z657⟩,⟨(R Z1762 u100 100),(R Z7075 u74 74),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2888,Z4666⟩,⟨⟨(R u90 Z907 90),(R u61 Z6431 61),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1986 7),Z7269,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R (R (R Z5103 u29 29) u84 84) u100 100)⟩⟩,⟨⟨⟨Z157,Z5441,Z157,Z157⟩,⟨Z1197,(R Z6804 u52 52),Z1197,Z1197⟩,⟨(R Z2345 u125 125),(R Z7590 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3782⟩,⟨⟨(R u71 Z368 71),(R Z5575 u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u127 Z1589 127),Z6938,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2605,(R Z7810 u52 52),Z2605,Z2605⟩,Z4358⟩,⟨⟨(R u7 Z719 7),(R Z5757 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u100 100),(R Z7120 u74 74),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2963 121),(R Z4925 u100 100)⟩,⟨⟨Z940,(R (R u61 (R Z6711 u52 52) 61) u119 119),Z940,Z940⟩,⟨Z2038,Z7370,Z2038,Z2038⟩,Z3445,(R (R (R Z5130 u45 45) u84 84) u100 100)⟩⟩,⟨⟨⟨Z270,(R Z5499 u53 53),Z270,Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6829 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2426 u63 63),(R Z7647 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3863⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z5628 u45 45) u53 53),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6984,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2693,Z4442⟩,⟨⟨(R Z779 u12 12),(R Z5847 u53 53),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,(R Z7155 u74 74),Z1919,Z1919⟩,(R (R Z3119 u122 122) u128 128),(R Z4979 u100 100)⟩,⟨⟨Z1053,(R Z6733 u74 74),Z1053,Z1053⟩,⟨Z2076,(R Z7434 u28 28),Z2076,Z2076⟩,Z3517,(R (R (R Z5168 u45 45) u53 53) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22451 ok22451)
