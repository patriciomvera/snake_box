import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s23156 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 136351656640566) (lf 97318121808009) (lf 97318121808009)) (node (lf 131956429389968) (lf 7969849206241004863510) (lf 131956429389968) (lf 131956429389968)) (lf 811059)) (node (node (lf 7527046286980775231620) (lf 105564391079976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 9150548947436481200212) (lf 106114751783085) (lf 106114751783085)) (lf 8120901719) (lf 3227941)) (node (node (lf 188437) (lf 7896161321232462676012) (lf 188437) (lf 188437)) (node (lf 4362575925) (lf 16643981412) (lf 4362575925) (lf 4362575925)) (lf 15772442787) (lf 3514795)) (node (node (lf 15235063971) (lf 1008905279020679220) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 7231916385199915925512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61030076604459) (lf 1116991672963498036))) (node (node (node (lf 1335435) (lf 112160655638556) (lf 1335435) (lf 1335435)) (node (lf 15771984035) (lf 963875880085143616) (lf 15771984035) (lf 15771984035)) (node (lf 12544308434414017740820) (lf 7969849211738563002400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2007221)) (node (node (lf 3288473613) (lf 11275026472) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 128657088397396) (lf 3691421747) (lf 3691421747)) (lf 1117015867454570708) (lf 3309873)) (node (node (lf 18143888236557) (lf 11543461932) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592305) (lf 1044916485665652756) (lf 4362592305) (lf 4362592305)) (lf 131407277777123) (lf 3342703)) (node (node (lf 99517145063557) (lf 8855491096656953032756) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 8781695088973470040072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726061) (lf 1117009264881107028))) (node (node (node (lf 13221798021) (lf 7527046293573482151976) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 8634112159970596012096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 8191147093527231856678) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 7822230229749414133804) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 128657222615126) (lf 135802505322647) (lf 135802505322647)) (lf 53332690034775) (lf 3408201)) (node (node (lf 990879889489035404) (lf 8486322028001467220020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 7010438362724686807048) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 127005875314855) (lf 918834386253217846) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906480325) (lf 7969669056758351577100) (lf 15906480325) (lf 15906480325)) (lf 131407411994831) (lf 15436144742))) (node (node (node (lf 92368641532036) (lf 7084369471799921393704) (lf 92368641532036) (lf 92368641532036)) (node (lf 12819243183) (lf 1053954470105006156) (lf 12819243183) (lf 12819243183)) (node (lf 135804116066455) (lf 8560262136579375169606) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 117110136348821) (lf 9150404810258172526636) (lf 117110136348821) (lf 117110136348821)) (node (lf 991287) (lf 16643981402) (lf 991287) (lf 991287)) (lf 15101321433) (lf 3408215)) (node (node (lf 53330676293661) (lf 918833286741590068) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 8560009900915381501960) (lf 117111747289221) (lf 117111747289221)) (lf 66527500738601) (lf 954855489039663144)) (node (node (lf 57727112241161) (lf 1053942375477100598) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 7010483406417541988374) (lf 14966972619) (lf 14966972619)) (lf 16175194345) (lf 7895981168451274506268)))) (node (node (node (node (lf 548875) (lf 819740900799725596) (lf 548875) (lf 548875)) (node (lf 792726454291169416) (lf 918839883811356736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 8560172038198548529174) (lf 14430150867) (lf 14430150867)) (lf 2007267)) (node (node (lf 81605370723245044590002182) (lf 112161460944936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766697) (lf 1117009263874228308) (lf 106114751766697) (lf 106114751766697)) (lf 8120901717) (lf 3260711)) (node (node (lf 5972877321) (lf 8486457131592242069548) (lf 5972877321) (lf 5972877321)) (node (lf 4094074909) (lf 136354877866086) (lf 4094074909) (lf 4094074909)) (lf 13134604255219359170628) (lf 3457381)) (node (node (lf 1351717) (lf 1116991671688183860) (lf 1351717) (lf 1351717)) (node (lf 7047159879) (lf 7969876220142187741192) (lf 7047159879) (lf 7047159879)) (lf 131407546245291) (lf 963870384875814966))) (node (node (node (lf 1597603) (lf 117658213859356) (lf 1597603) (lf 1597603)) (node (lf 33538393350187) (lf 105559827890240) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307530389) (lf 7453376406470775062560) (lf 119311307530389) (lf 119311307530389)) (lf 8121147447)) (node (node (lf 9731940489) (lf 1035920280117870632) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025196665124454420) (lf 117654455795798) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 52232909840411) (lf 3244351)) (node (node (lf 33537319477261) (lf 1080958476085919788) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362575905) (lf 5534653800828964536328) (lf 4362575905) (lf 4362575905)) (lf 131407277777095) (lf 3457393)) (node (node (lf 810740302977712260) (lf 131953475846196) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 927853687049044106) (lf 6051198665889813790732) (lf 927853687049044106) (lf 927853687049044106)) (lf 1080994218401956012) (lf 14362402902))) (node (node (node (lf 581639) (lf 8855211866882985787432) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8855491103254022799424) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 7305793449980110340134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905708437720)) (node (node (lf 14161240211) (lf 810742497637990444) (lf 14161240211) (lf 14161240211)) (node (lf 135252682399894) (lf 1117015860944044122) (lf 135252682399894) (lf 135252682399894)) (lf 12913153249393488019486) (lf 3342667)) (node (node (lf 6375612447) (lf 7822284277342989189172) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 7969669054559328321544) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 112162400469046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 7969669061156398088212) (lf 1695823) (lf 1695823)) (lf 8855513644349823500462) (lf 16107233392))) (node (node (node (lf 614411) (lf 8855256902879259574312) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 123158993305676) (lf 16040452267) (lf 16040452267)) (lf 9076770979996205891734) (lf 3244303)) (node (node (lf 954862087519248530) (lf 864785692495446060) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 434217) (lf 9150639026026098540640) (lf 434217) (lf 434217)) (lf 123709890961569) (lf 3391835)) (node (node (lf 123708011454621) (lf 7896161325630509187124) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561924366468) (lf 8560027915313891016712) (lf 116561924366468) (lf 116561924366468)) (lf 8121032745) (lf 92368037249064)) (node (node (lf 7046766629) (lf 123157516910646) (lf 7046766629) (lf 7046766629)) (node (lf 16040845519) (lf 7969714098252183502870) (lf 16040845519) (lf 16040845519)) (lf 132507057856689) (lf 8855211860285916020764)))) (node (node (node (node (lf 1138821) (lf 7527136358968959959068) (lf 1138821) (lf 1138821)) (node (lf 1044931881915941000) (lf 8265096213702441074752) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14430134419) (lf 7969903249436533407766) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 1695889) (lf 8634031081983163662376) (lf 1695889) (lf 1695889)) (node (lf 132504104607913) (lf 9150593983432754987092) (lf 132504104607913) (lf 132504104607913)) (lf 794713) (lf 3162411)) (node (node (lf 729109) (lf 8265105209906579554348) (lf 729109) (lf 729109)) (node (lf 11732417495893667069982) (lf 136355548954736) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 13134604255219358924836) (lf 3342697)) (node (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973254153) (lf 8560181037701221892104) (lf 5973254153) (lf 5973254153)) (lf 131407411765419) (lf 1080963975187660854))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (node (lf 11068316686594672508964) (lf 8855446067257749012544) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 119311307415701) (lf 6494001601647080685604) (lf 119311307415701) (lf 119311307415701)) (lf 16712130775)) (node (node (lf 10805715081) (lf 11275108392) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 14362034262) (lf 1499191) (lf 1499191)) (lf 12765696388194831515674) (lf 3408193)) (node (node (lf 86322065875085) (lf 9150638997438796218412) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624206496) (lf 7231790284410349322248) (lf 106115624206496) (lf 106115624206496)) (lf 131407143526599) (lf 3424627)) (node (node (lf 56628540153895) (lf 7896071254737473241142) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 7010429357724455305228) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 110620845065368920025317422) (lf 126452897726564))) (node (node (node (lf 1630343) (lf 7822230227550390878248) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 8560262118987189125158) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 5704491029) (lf 98967589650476) (lf 5704491029) (lf 5704491029)) (node (lf 3691421737) (lf 136347495727194) (lf 3691421737) (lf 3691421737)) (lf 123160269340878) (lf 3490125)) (node (node (lf 6375596055) (lf 864790091213045812) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 6125039683181291503624) (lf 15235375299) (lf 15235375299)) (lf 7047274597) (lf 3539325)) (node (node (lf 1384489) (lf 8855392018564662329398) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 7969885233938512265236) (lf 6375989319) (lf 6375989319)) (lf 1974385) (lf 6715371533333206204444))) (node (node (node (lf 1663115) (lf 7896071247040891846696) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 9150621000632472748108) (lf 1450033) (lf 1450033)) (lf 53332287348821) (lf 3227927)) (node (node (lf 5838725143) (lf 8633941012189639344172) (lf 5838725143) (lf 5838725143)) (node (lf 8120705065) (lf 136354475212896) (lf 8120705065) (lf 8120705065)) (lf 1859683) (lf 3539291)) (node (node (lf 123158188531868) (lf 8855392017465150701620) (lf 123158188531868) (lf 123158188531868)) (node (lf 118211393151171) (lf 7231871349203642138632) (lf 118211393151171) (lf 118211393151171)) (lf 136904835915945) (lf 864785690750451719)) (node (node (lf 7046766601) (lf 12214632502) (lf 7046766601) (lf 7046766601)) (node (lf 16175079629) (lf 8191093041535610290198) (lf 16175079629) (lf 16175079629)) (lf 974965) (lf 7084360458003596869660)))) (node (node (node (node (lf 1204359) (lf 8633941003393546321948) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 9150539929242110165056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 7231871362397781671968) (lf 48933972254741) (lf 48933972254741)) (lf 958549)) (node (node (lf 1695879) (lf 8265105207707556298792) (lf 1695879) (lf 1695879)) (node (lf 8855234388183685070992) (lf 14227898452) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 136903762043093) (lf 3522861)) (node (node (lf 1269787) (lf 94564711612460) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 720652914045222924) (lf 106115691372719) (lf 106115691372719)) (lf 57731273252903) (lf 3457387)) (node (node (lf 99517145063587) (lf 12080414772) (lf 99517145063587) (lf 99517145063587)) (node (lf 1477237858288320520) (lf 8191327221019652587528) (lf 1477237858288320520) (lf 1477237858288320520)) (lf 1062978719843958954) (lf 12886007872))) (node (node (node (lf 11074117765) (lf 128653330300956) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1053947873035321408) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 7231916400593078714404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577650871)) (node (node (lf 1319057) (lf 9150666016837537234984) (lf 1319057) (lf 1319057)) (node (lf 3691307031) (lf 14362116182) (lf 3691307031) (lf 3691307031)) (lf 14832804045) (lf 3227975)) (node (node (lf 720662262378037388) (lf 136350985551916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953452704) (lf 5903633718300100444168) (lf 12953452704) (lf 12953452704)) (lf 135805726941351) (lf 3424633)) (node (node (lf 88859811120685952352403462) (lf 9150449851752004452406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 7969660049559096819724) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507192090855) (lf 819207))) (node (node (node (lf 79174032212100) (lf 8486313014205142695976) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 9150539935839179931724) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 8191327254005001420868) (lf 122609976631495) (lf 122609976631495)) (lf 1941725)) (node (node (lf 117108525670547) (lf 7896026213243641315372) (lf 117108525670547) (lf 117108525670547)) (node (lf 532535) (lf 15435874394) (lf 532535) (lf 532535)) (lf 1585320401457315872) (lf 3473749)) (node (node (lf 2214830097) (lf 9150449850652492824628) (lf 2214830097) (lf 2214830097)) (node (lf 6778626117) (lf 7305631303900850290696) (lf 6778626117) (lf 6778626117)) (lf 66528037642341) (lf 810740295393411083)) (node (node (lf 26940786663433) (lf 8855401025763917086774) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695943) (lf 7305604289999667413014) (lf 1695943) (lf 1695943)) (lf 202317723713584) (lf 9150341751067296202780))) (node (node (node (lf 95118293049477) (lf 8486367057400671240232) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 136353133035596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6510288983) (lf 3277083)) (node (node (lf 100065692762246) (lf 8265060173910305767468) (lf 100065692762246) (lf 100065692762246)) (node (lf 1556650) (lf 1080992560946430052) (lf 1556650) (lf 1556650)) (lf 15772475619) (lf 3408225)) (node (node (lf 2885984291) (lf 963869283015376948) (lf 2885984291) (lf 2885984291)) (node (lf 963883583311200390) (lf 8191102041038283653128) (lf 963883583311200390) (lf 963883583311200390)) (lf 136355080093864) (lf 864790093561856052)) (node (node (lf 128104447402149) (lf 9150639002936354357302) (lf 128104447402149) (lf 128104447402149)) (node (lf 131956429406412) (lf 8560036930209727168534) (lf 131956429406412) (lf 131956429406412)) (lf 1007715) (lf 810733700873879580))))) (node (node (node (node (node (lf 286727) (lf 7084369465202851627036) (lf 286727) (lf 286727)) (node (lf 128104984289445) (lf 7896125303430559924288) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 8560145016600784257046) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 253969) (lf 7822338313941447966760) (lf 253969) (lf 253969)) (node (lf 106114751783081) (lf 117661971955796) (lf 106114751783081) (lf 106114751783081)) (lf 6510288981) (lf 3162407)) (node (node (lf 2214780937) (lf 954857685043019820) (lf 2214780937) (lf 2214780937)) (node (lf 4362575917) (lf 128658296356966) (lf 4362575917) (lf 4362575917)) (lf 1053968771877191842) (lf 3375461)) (node (node (lf 11476983971) (lf 98962758123572) (lf 11476983971) (lf 11476983971)) (node (lf 5973270597) (lf 7969786148149640167432) (lf 5973270597) (lf 5973270597)) (lf 13355992209000575549514) (lf 12080701492))) (node (node (node (lf 1597579) (lf 954848889621086236) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 9150548936441364922432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308436063486509076) (lf 7305793446681575456800) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023543)) (node (node (lf 2214731785) (lf 1008898682219397160) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 9150666041026793046100) (lf 1482805) (lf 1482805)) (lf 136354006221012) (lf 3424565)) (node (node (lf 33537319477275) (lf 8855446056262632734764) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592289) (lf 909815093511405600) (lf 4362592289) (lf 4362592289)) (lf 128108608643271) (lf 3375473)) (node (node (lf 99517413499013) (lf 9150639001836842729524) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 5534689831825006821388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175177933) (lf 1080981567373705302))) (node (node (node (lf 73735) (lf 7822194198753371848744) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 8855473088855513284672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641470535) (lf 8560081975002093977638) (lf 52232641470535) (lf 52232641470535)) (lf 136905775456473)) (node (node (lf 14161191059) (lf 7896017206044386557996) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9150666042126304673878) (lf 135801968320663) (lf 135801968320663)) (lf 53332690034767) (lf 3424585)) (node (node (lf 2214846491) (lf 9150404814656219037748) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 7231799291609604079624) (lf 13624713411) (lf 13624713411)) (lf 8781695141208057757862) (lf 3219847)) (node (node (lf 100617059360931) (lf 8486421108292781178934) (lf 100617059360931) (lf 100617059360931)) (node (lf 15906480269) (lf 7453178237092054122508) (lf 15906480269) (lf 15906480269)) (lf 131407411994799) (lf 15435874315))) (node (node (node (lf 106507) (lf 819747497869492264) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1117004865827717196) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061571270) (lf 3514795)) (node (node (lf 117110136283269) (lf 100067101294636) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362510377) (lf 1117015860944076896) (lf 4362510377) (lf 4362510377)) (lf 123710025179297) (lf 3424599)) (node (node (lf 6510092321) (lf 8855355988668131672116) (lf 6510092321) (lf 6510092321)) (node (lf 116561924366530) (lf 6125057697579801018376) (lf 116561924366530) (lf 116561924366530)) (lf 7047258153) (lf 963862688294420520)) (node (node (lf 3288670245) (lf 1080963973643976758) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 7231844335302459260950) (lf 16040714443) (lf 16040714443)) (lf 132507192074417) (lf 774704904525938716)))) (node (node (node (node (lf 286739) (lf 8486322014807327686684) (lf 286739) (lf 286739)) (node (lf 1044931881915957412) (lf 9150503900445091135552) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14295916739) (lf 7969885235038023893014) (lf 14295916739) (lf 14295916739)) (lf 2007251)) (node (node (lf 1187979) (lf 7896161319033439420456) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 14227816532) (lf 106114751766673) (lf 106114751766673)) (lf 729173) (lf 3309863)) (node (node (lf 729111) (lf 9150539918246993887276) (lf 729111) (lf 729111)) (node (lf 4094009373) (lf 9150666053121420951658) (lf 4094009373) (lf 4094009373)) (lf 13134604255219359170596) (lf 3506533)) (node (node (lf 29140078370853) (lf 12080332852) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 8560172030501967134728) (lf 5973270537) (lf 5973270537)) (lf 130307900137643) (lf 100064618643510))) (node (node (node (lf 7158066364012550996100) (lf 1035913683048022044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 1053947873035239488) (lf 33538124898341) (lf 33538124898341)) (node (lf 117112149942421) (lf 8191327234213792120864) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679)) (node (node (lf 10805715085) (lf 1053934678895788072) (lf 10805715085) (lf 10805715085)) (node (lf 16376045732) (lf 1053959967663145046) (lf 16376045732) (lf 16376045732)) (lf 12765696389844703002698) (lf 3277119)) (node (node (lf 10478020867438799962132) (lf 1116987273641754668) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362477601) (lf 7969624018563054534664) (lf 4362477601) (lf 4362477601)) (lf 131407277777063) (lf 3482023)) (node (node (lf 810742502000967812) (lf 136351522422836) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634004080183119200394) (lf 6124985642184786214924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999) (lf 136348502523994))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 9150639008433912496192) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 7969876236634862157862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1121531563521933528)) (node (node (lf 945840594210685075) (lf 8486313016404165951532) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135252212498582) (lf 15033172058) (lf 135252212498582) (lf 135252212498582)) (lf 123710025162959) (lf 3375437)) (node (node (lf 4228112411) (lf 7896071253637961613364) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8191029983444245594120) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 3441021)) (node (node (lf 8486322021408760414342) (lf 7896161326730020814902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214727) (lf 8191075026037589147668) (lf 5302214727) (lf 5302214727)) (lf 1080995317913600174) (lf 16644104312))) (node (node (node (lf 1155211) (lf 9150404808059149271080) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1080976068271964236) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061472918) (lf 3260687)) (node (node (lf 954862087049461892) (lf 8265006130714777223212) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120606761) (lf 128657893703776) (lf 8120606761) (lf 8120606761)) (lf 15101304993) (lf 3440987)) (node (node (lf 123708011454609) (lf 8265096207105371308084) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 6272640657369000624136) (lf 1630279) (lf 1630279)) (lf 108807751488355205487820840) (lf 1035920282332479528)) (node (node (lf 3288670217) (lf 1035927976699265078) (lf 3288670217) (lf 3288670217)) (node (lf 15101190349) (lf 8191075027137100775446) (lf 15101190349) (lf 15101190349)) (lf 16175177905) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204357) (lf 7822284264148849655836) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 954868680830386240) (lf 1400875) (lf 1400875)) (node (lf 963886882651390098) (lf 8191327228716233981974) (lf 963886882651390098) (lf 963886882651390098)) (lf 135256306630866)) (node (node (lf 1433739) (lf 8855392010868080934952) (lf 1433739) (lf 1433739)) (node (lf 132503030800529) (lf 123159530176596) (lf 132503030800529) (lf 132503030800529)) (lf 8120967257) (lf 3195179)) (node (node (lf 270345) (lf 9150548925446248644652) (lf 270345) (lf 270345)) (node (lf 1432179319744348190) (lf 675614718748180488) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1892455) (lf 3359083)) (node (node (lf 88255274378863047984037892) (lf 1035926877187637300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7046995977) (lf 8781541966586139164680) (lf 7046995977) (lf 7046995977)) (lf 129207851638955) (lf 1116992772206690358))) (node (node (node (lf 11074084997) (lf 1080949679992897564) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 9150593972437638709312) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 8191102056431446442020) (lf 121510330671253) (lf 121510330671253)) (lf 16712130743)) (node (node (lf 11879456905) (lf 8855473075661373751336) (lf 11879456905) (lf 11879456905)) (node (lf 3691405351) (lf 9150593984532266614870) (lf 3691405351) (lf 3691405351)) (lf 15101305045) (lf 3522881)) (node (node (lf 121506572230805) (lf 128654404042796) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567408) (lf 7969660047360073564168) (lf 12953567408) (lf 12953567408)) (lf 131407143526567) (lf 3506547)) (node (node (lf 88858040197222780681601030) (lf 864791190724673590) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 7231790286609372577804) (lf 1679437) (lf 1679437)) (lf 13503521126143666798638) (lf 128651921014884))) (node (node (node (lf 139273) (lf 810740297943646248) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415303) (lf 7969849220534656024624) (lf 135804250415303) (lf 135804250415303)) (lf 1007677)) (node (node (lf 5704687637) (lf 7084369473998944649260) (lf 5704687637) (lf 5704687637)) (node (lf 450613) (lf 819290) (lf 450613) (lf 450613)) (lf 14967029966) (lf 3375445)) (node (node (lf 6375858207) (lf 8486367063997741006900) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 6493974564656153624584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584161895) (lf 3383707)) (node (node (lf 26940786663461) (lf 9150539923744552026166) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 8560181044298291658772) (lf 7449731143) (lf 7449731143)) (lf 62129856913457) (lf 7084306414808068325404))) (node (node (node (lf 42333143965709) (lf 864783493472190504) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416605737) (lf 9150639015030982262860) (lf 35737416605737) (lf 35737416605737)) (lf 5973401685) (lf 3277079)) (node (node (lf 5838921751) (lf 8855301941074556616748) (lf 5838921751) (lf 5838921751)) (node (lf 991297) (lf 1080990361923141732) (lf 991297) (lf 991297)) (lf 6913040483) (lf 3277151)) (node (node (lf 123158188531856) (lf 9150539922645040398388) (lf 123158188531856) (lf 123158188531856)) (node (lf 127007486173379) (lf 7305658325498614562824) (lf 127007486173379) (lf 127007486173379)) (lf 136905372803241) (lf 94567060504620)) (node (node (lf 89464347790445215167578120) (lf 8855473083357955145782) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15101173905) (lf 7305658333195195957270) (lf 15101173905) (lf 15101173905)) (lf 1007735) (lf 7527082315773431414812)))) (node (node (node (node (lf 1335431) (lf 8855301932278463594524) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 116561118134336) (lf 11745468587) (lf 11745468587)) (node (lf 12544308436063486623812) (lf 7231916398394055458848) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958517)) (node (node (lf 1695919) (lf 9150548923247225389096) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 9150621005030519259220) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 136904298930391) (lf 3178801)) (node (node (lf 10404368998033136959498) (lf 1053936877918961708) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292335) (lf 720652914447876108) (lf 12819292335) (lf 12819292335)) (lf 61029808136231) (lf 3211631)) (node (node (lf 99517413499043) (lf 8855473082258443518004) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477237858288304136) (lf 8560262102494514708488) (lf 1477237858288304136) (lf 1477237858288304136)) (lf 1071985919098699946) (lf 1117004866834595916))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1080969471202197568) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 7969903257133114802212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1117028512710705334)) (node (node (lf 1450129) (lf 131952670539816) (lf 1450129) (lf 1450129)) (node (lf 34638307581975) (lf 8634112172065223917654) (lf 34638307581975) (lf 34638307581975)) (lf 14832803997) (lf 3260743)) (node (node (lf 990879889489084564) (lf 7822239241346715402292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 6124994647185017716744) (lf 1597507) (lf 1597507)) (lf 131407143297191) (lf 3449251)) (node (node (lf 96218610196643) (lf 105565330604086) (lf 96218610196643) (lf 96218610196643)) (node (lf 182524098150412) (lf 8191020978444014092300) (lf 182524098150412) (lf 182524098150412)) (lf 132507192090831) (lf 1138788))) (node (node (node (lf 756683911430455428) (lf 8855247895680004816936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449600047) (lf 116561923440716) (lf 7449600047) (lf 7449600047)) (node (lf 118211661586583) (lf 8560262135479863541828) (lf 118211661586583) (lf 118211661586583)) (lf 16376496348)) (node (node (lf 117110136283283) (lf 819749696892747820) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705079) (lf 1117021358502264922) (lf 8120705079) (lf 8120705079)) (lf 193520556818464) (lf 3490133)) (node (node (lf 4362346525) (lf 105565196386356) (lf 4362346525) (lf 4362346525)) (node (lf 6778691653) (lf 7453205256490795139080) (lf 6778691653) (lf 6778691653)) (lf 7584161893) (lf 819747500218302504)) (node (node (lf 57727649128487) (lf 9150548930943806783542) (lf 57727649128487) (lf 57727649128487)) (node (lf 1827023) (lf 7969687076654419230742) (lf 1827023) (lf 1827023)) (lf 202317723664432) (lf 6715389547731715719196))) (node (node (node (lf 112711552966797) (lf 8633941009990616088616) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494649641645491191848) (lf 963886874530332756) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 6510288983) (lf 3490077)) (node (node (lf 117657878806662) (lf 918828888695078956) (lf 117657878806662) (lf 117657878806662)) (node (lf 1556634) (lf 15704342628) (lf 1556634) (lf 1556634)) (lf 15504007363) (lf 3440993)) (node (node (lf 2886000675) (lf 8855401024664405458996) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 8560036922513145774088) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1117024664621465768) (lf 963869285364187188)) (node (node (lf 97318121824393) (lf 128655075131446) (lf 97318121824393) (lf 97318121824393)) (node (lf 123159128408208) (lf 7305703369191469744150) (lf 123159128408208) (lf 123159128408208)) (lf 1007699) (lf 810733701544968220))))) (node (node (node (node (node (lf 155659) (lf 7822239228152575868956) (lf 155659) (lf 155659)) (node (lf 128104447385737) (lf 918839883140268096) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107603027) (lf 7305793441184017317910) (lf 6107603027) (lf 6107603027)) (lf 111830139851395718072385586)) (node (node (lf 385041) (lf 918826689671823400) (lf 385041) (lf 385041)) (node (lf 132503030849705) (lf 116554944168020) (lf 132503030849705) (lf 132503030849705)) (lf 66526963769429) (lf 3211559)) (node (node (lf 270359) (lf 8265096202707324796972) (lf 270359) (lf 270359)) (node (lf 4362575901) (lf 9150666050922397696102) (lf 4362575901) (lf 4362575901)) (lf 55531981545509) (lf 3391845)) (node (node (lf 15235080355) (lf 1053941275965472820) (lf 15235080355) (lf 15235080355)) (node (lf 7047012421) (lf 8560081958509419560968) (lf 7047012421) (lf 7047012421)) (lf 13355992209000575549482) (lf 918834388602028086))) (node (node (node (lf 1335443) (lf 9150539909450900865052) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 121510599237843) (lf 8191237162221244547104) (lf 121510599237843) (lf 121510599237843)) (lf 8121147495)) (node (node (lf 3288473609) (lf 8486511172588747358248) (lf 3288473609) (lf 3288473609)) (node (lf 4094074917) (lf 131955623329876) (lf 4094074917) (lf 4094074917)) (lf 136354476007638) (lf 3473717)) (node (node (lf 33537051025421) (lf 123156845821996) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356162593) (lf 1103489671851704356) (lf 35738356162593) (lf 35738356162593)) (lf 128108608643239) (lf 3408241)) (node (node (lf 810742502202319010) (lf 128654940913716) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 129206375243971) (lf 5682263784414951669772) (lf 129206375243971) (lf 129206375243971)) (lf 16175177901) (lf 1117010364392734806))) (node (node (node (lf 188423) (lf 774711501595705384) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 9150620994035402981440) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 7305766428382346068006) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933528)) (node (node (lf 10403111059) (lf 810742496966901804) (lf 10403111059) (lf 10403111059)) (node (lf 104465886920854) (lf 131955757547606) (lf 104465886920854) (lf 104465886920854)) (lf 53332690034719) (lf 3490121)) (node (node (lf 2214846487) (lf 100067638165556) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 7305586267904576503816) (lf 14161584323) (lf 14161584323)) (lf 9076843046387410583718) (lf 3375485)) (node (node (lf 127005875298467) (lf 8633995060882726027318) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 7453205258689818394636) (lf 130305886822541) (lf 130305886822541)) (lf 1080995317913796814) (lf 1117021359509012586))) (node (node (node (lf 221195) (lf 8486322021404397453352) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 13690945612) (lf 11745452199) (lf 11745452199)) (lf 8191327264458147414166) (lf 3162383)) (node (node (lf 810733704834072708) (lf 7527136367765052981292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532533) (lf 15033204832) (lf 532533) (lf 532533)) (lf 15101321377) (lf 3490135)) (node (node (lf 106113677893777) (lf 9150503893848021368884) (lf 106113677893777) (lf 106113677893777)) (node (lf 112163408068740) (lf 6493992579054663139336) (lf 112163408068740) (lf 112163408068740)) (lf 8121098345) (lf 92368037167144)) (node (node (lf 26940786647049) (lf 1116992771199811638) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 7305631311597431685142) (lf 14966972615) (lf 14966972615)) (lf 16175194289) (lf 8486276978811053899804)))) (node (node (node (node (lf 548899) (lf 9150404801462079504412) (lf 548899) (lf 548899)) (node (lf 1044928033423917192) (lf 112163071557696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916691) (lf 8191246163922941165590) (lf 14295916691) (lf 14295916691)) (lf 2023651)) (node (node (lf 1187975) (lf 8265096200508301541416) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 1008922871475208276) (lf 132504104607917) (lf 132504104607917)) (lf 8120901717) (lf 3326247)) (node (node (lf 270357) (lf 116559775957036) (lf 270357) (lf 270357)) (node (lf 1564735) (lf 131957099724906) (lf 1564735) (lf 1564735)) (lf 107598678058756990325784612) (lf 3359079)) (node (node (lf 55528357437477) (lf 8855446060660679245876) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047012361) (lf 7969885227341442498568) (lf 7047012361) (lf 7047012361)) (lf 131407411962059) (lf 1035927978913873974))) (node (node (node (lf 1089541) (lf 10469720092) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 1116998268757950528) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 8560262115688654241824) (lf 121510599237829) (lf 121510599237829)) (lf 7986667575)) (node (node (lf 11879456909) (lf 1080956277062664232) (lf 11879456909) (lf 11879456909)) (node (lf 16376045716) (lf 1080981565830021206) (lf 16376045716) (lf 16376045716)) (lf 12765696389844703002650) (lf 3309887)) (node (node (lf 10478020867438799912972) (lf 11543543852) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11806208975238779502624) (lf 5534689829625983565832) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 135805324288199) (lf 3506545)) (node (node (lf 810742502202318980) (lf 7527136373262611120182) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1053955576194228362) (lf 6272559594774731063308) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 62129856929895) (lf 1106010))) (node (node (node (lf 1237127) (lf 6715425583125804515368) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 128655746220096) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748119) (lf 7969885243834116915238) (lf 119311441748119) (lf 119311441748119)) (lf 136905574121688)) (node (node (lf 1220629) (lf 8855247897879028072492) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 128649974808666) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15034212566) (lf 3440973)) (node (node (lf 6375596059) (lf 864790090541957172) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8559964864919107715080) (lf 15235342531) (lf 15235342531)) (lf 62129454243941) (lf 3473789)) (node (node (lf 8486322024707362447494) (lf 954863183272247350) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6375989323) (lf 7305793440084505690132) (lf 6375989323) (lf 6375989323)) (lf 1080995317645164718) (lf 6346436651858344083484))) (node (node (node (lf 1269899) (lf 100066832859176) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1117004865827799116) (lf 16040452263) (lf 16040452263)) (lf 9076798001593970114710) (lf 3293455)) (node (node (lf 954862087519248516) (lf 864785693166534700) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 991285) (lf 9150666047623862812768) (lf 991285) (lf 991285)) (lf 15101272225) (lf 3473755)) (node (node (lf 105563922071696) (lf 954862083760619572) (lf 105563922071696) (lf 105563922071696)) (node (lf 6912925767) (lf 6494001586253917896712) (lf 6912925767) (lf 6912925767)) (lf 136905372803303) (lf 1116985075625295912)) (node (node (lf 7046832169) (lf 1080963973644058678) (lf 7046832169) (lf 7046832169)) (node (lf 16174932173) (lf 8560009908611962896406) (lf 16174932173) (lf 16174932173)) (lf 16175145137) (lf 94568469331996)))) (node (node (node (node (lf 1335429) (lf 864776897073512476) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 8486457142587358347328) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1744981) (lf 8560262110191096102934) (lf 1744981) (lf 1744981)) (lf 991349)) (node (node (lf 1695883) (lf 116559507521576) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 1080980466318475348) (lf 132504104607889) (lf 132504104607889)) (lf 991321) (lf 3326251)) (node (node (lf 729121) (lf 117659287601196) (lf 729121) (lf 729121)) (node (lf 12953575607) (lf 675614719150833672) (lf 12953575607) (lf 12953575607)) (lf 61029942616135) (lf 3391851)) (node (node (lf 88255274414891845003001860) (lf 1080962874132430900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159817) (lf 7969903241739952013320) (lf 7047159817) (lf 7047159817)) (lf 1071986469458690250) (lf 1116992772475125814))) (node (node (node (lf 13221568645) (lf 10469802012) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 123158187999296) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 8560036937906308562980) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781975)) (node (node (lf 1187977) (lf 9150620980841263448104) (lf 1187977) (lf 1187977)) (node (lf 4228309031) (lf 123159664394326) (lf 4228309031) (lf 4228309031)) (lf 15101305037) (lf 3547567)) (node (node (lf 121506840682645) (lf 9150666019036560490540) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953567392) (lf 8559955857719852957704) (lf 12953567392) (lf 12953567392)) (lf 127008828350631) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 8486367065097252634678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098199620) (lf 7305577262904345001996) (lf 182524098199620) (lf 182524098199620)) (lf 13503521126143398363182) (lf 131950455947364))) (node (node (node (lf 335881) (lf 8264952085320225423400) (lf 335881) (lf 335881)) (node (lf 7449468971) (lf 7896161338824648720460) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 7969885260326791331908) (lf 119311441649815) (lf 119311441649815)) (lf 958525)) (node (node (lf 46732801187861) (lf 7527091331768779194412) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120623157) (lf 1080990361923141722) (lf 8120623157) (lf 8120623157)) (lf 1843297) (lf 3391829)) (node (node (lf 1318945) (lf 8633941016587685855284) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 7010483398720960593928) (lf 1613893) (lf 1613893)) (lf 8121032807) (lf 1116978478555529244)) (node (node (lf 2751782949) (lf 116560447045686) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 8191327227616722354196) (lf 7449862223) (lf 7449862223)) (lf 202317723713640) (lf 8264898035527627112476))) (node (node (node (lf 42334217805837) (lf 8265006128515753967656) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672361) (lf 128656551526476) (lf 62125695672361) (lf 62125695672361)) (lf 66526426882133) (lf 3293463)) (node (node (lf 84023517546408279781031942) (lf 9150449846254446313516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 991273) (lf 1117019159478976612) (lf 991273) (lf 991273)) (lf 7181475939) (lf 3318163)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 7453232278088559411208) (lf 127008023044291) (lf 127008023044291)) (lf 136355549880550) (lf 1116987274648551468)) (node (node (lf 97318121824421) (lf 126456051843126) (lf 97318121824421) (lf 97318121824421)) (node (lf 16174915729) (lf 7969741119849947774998) (lf 16174915729) (lf 16174915729)) (lf 974947) (lf 7822230220953321111580)))) (node (node (node (node (lf 1597575) (lf 9150449837458353291292) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 963875879414054976) (lf 15772000427) (lf 15772000427)) (node (lf 12544308436063486623764) (lf 7305703374689027883040) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2040053)) (node (node (lf 927837190414745734) (lf 92365688356904) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8855301943827497287824) (lf 126458065109076) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 136904298930389) (lf 3211569)) (node (node (lf 10537361555) (lf 1080958476085837868) (lf 10537361555) (lf 10537361555)) (node (lf 105565935550638) (lf 1103489670777962516) (lf 105565935550638) (lf 105565935550638)) (lf 108203214782563847118798918) (lf 3285391)) (node (node (lf 99517413531813) (lf 9150620987438333214772) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 8781623031379431981064) (lf 1663051) (lf 1663051)) (lf 16175177963) (lf 1035944471588290644))) (node (node (node (lf 11074183301) (lf 6641602578033813061672) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1116998268758032448) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 8781623046772594769956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2039929)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 9150621006130030886998) (lf 105015642742935) (lf 105015642742935)) (lf 14832738461) (lf 3293511)) (node (node (lf 990879889489084556) (lf 7896026217641687826484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 6272568599774962565128) (lf 4765294659) (lf 4765294659)) (lf 135805189808295) (lf 3473785)) (node (node (lf 100617059377319) (lf 7822338321638029361206) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980293) (lf 8559955859918876213260) (lf 13758980293) (lf 13758980293)) (lf 132507192058063) (lf 1080990363466727526))) (node (node (node (lf 92368171745412) (lf 9150395800859894513704) (lf 92368171745412) (lf 92368171745412)) (node (lf 11879702699) (lf 963882476483821644) (lf 11879702699) (lf 11879702699)) (node (lf 122609976533143) (lf 8781695121958818873412) (lf 122609976533143) (lf 122609976533143)) (lf 3318163)) (node (node (lf 99516339626117) (lf 8486322023603420708908) (lf 99516339626117) (lf 99516339626117)) (node (lf 450601) (lf 15704342618) (lf 450601) (lf 450601)) (lf 1585320401457315872) (lf 3539285)) (node (node (lf 6509830173) (lf 7822338320538517733428) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 7969714090555602108424) (lf 55531042086981) (lf 55531042086981)) (lf 62129454227497) (lf 864783496492089384)) (node (node (lf 2751782921) (lf 117659958689846) (lf 2751782921) (lf 2751782921)) (node (lf 1958095) (lf 6125039690877872898070) (lf 1958095) (lf 1958095)) (lf 132507192107241) (lf 7527046286976412385308))) (node (node (node (lf 7527046280383705464964) (lf 8855301938875533361192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 8265105231896812109908) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8120901719) (lf 3522845)) (node (node (lf 963870385950048390) (lf 9150503889449974857772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12752076954) (lf 1117024657037197412) (lf 12752076954) (lf 12752076954)) (lf 15504007331) (lf 3473761)) (node (node (lf 11208532131) (lf 9150548929844295155764) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 8781397851398063046664) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 136355549880488) (lf 98965107015732)) (node (node (lf 128104984289447) (lf 9150666024534118629430) (lf 128104984289447) (lf 128104984289447)) (node (lf 131955221430416) (lf 7969786155846221561878) (lf 131955221430416) (lf 131955221430416)) (lf 1007667) (lf 8855247889082935050268))))) (node (node (node (node (node (lf 286731) (lf 7896026204447548293148) (lf 286731) (lf 286731)) (node (lf 128104984289417) (lf 8265060184905422045248) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107619411) (lf 7969876227838769135638) (lf 6107619411) (lf 6107619411)) (lf 2023669)) (node (node (lf 647199) (lf 9150503887250951602216) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 1053958868151517268) (lf 132504104607919) (lf 132504104607919)) (lf 6510288981) (lf 3227943)) (node (node (lf 188425) (lf 954857685714108460) (lf 188425) (lf 188425)) (node (lf 4094074925) (lf 131956831289446) (lf 4094074925) (lf 4094074925)) (lf 57731139018789) (lf 3424613)) (node (node (lf 15235113123) (lf 1080962874132348980) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 7305793433487435923464) (lf 4765294601) (lf 4765294601)) (lf 13355992207350703931434) (lf 954863185621057590))) (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1008911876090445888) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 8781532972581023940640) (lf 119311307530437) (lf 119311307530437)) (lf 8121147479)) (node (node (lf 3288604689) (lf 123156577386536) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 136353669906516) (lf 3557072917) (lf 3557072917)) (lf 136354476007636) (lf 3522869)) (node (node (lf 18143888187405) (lf 1053936877919043628) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575921) (lf 5460866824533992112136) (lf 4362575921) (lf 4362575921)) (lf 135805726957799) (lf 3441009)) (node (node (lf 774711505958748292) (lf 9150666023434607001652) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129206509461699) (lf 5903624713299868942348) (lf 129206509461699) (lf 129206509461699)) (lf 15906480301) (lf 1117010364661170262))) (node (node (node (lf 319495) (lf 8486276985408123666472) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 8560145025396877279270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905708437736)) (node (node (lf 14161207443) (lf 8264952087519248678956) (lf 14161207443) (lf 14161207443)) (node (lf 135252682399910) (lf 136353804124246) (lf 135252682399910) (lf 135252682399910)) (lf 105784551419033653416149022) (lf 3244363)) (node (node (lf 4228128799) (lf 7527136372163099492404) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 7453160220494521352200) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266164902) (lf 3391869)) (node (node (lf 6715398561535624495238) (lf 9150503894947532996662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854107422429315212) (lf 5903633724897170210836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1080995317913796782) (lf 15704580202))) (node (node (node (lf 352267) (lf 8633895973994342301736) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 9150593979034708475980) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571222) (lf 3211535)) (node (node (lf 954848892909928580) (lf 7822284272944942678060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705077) (lf 126458870415456) (lf 8120705077) (lf 8120705077)) (lf 15101305049) (lf 3359067)) (node (node (lf 123705863938193) (lf 112162266251316) (lf 123705863938193) (lf 123705863938193)) (node (lf 116561454579844) (lf 7231862342004387381256) (lf 116561454579844) (lf 116561454579844)) (lf 7584161833) (lf 1008898684568207400)) (node (node (lf 2751766537) (lf 12214550582) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 7453205264187376533526) (lf 16040714439) (lf 16040714439)) (lf 16175177961) (lf 8633850931400998748188)))) (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957384) (lf 7896161332227578953792) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14430134467) (lf 8781541974282720559126) (lf 14430134467) (lf 14430134467)) (lf 2023635)) (node (node (lf 1433745) (lf 954855486690852904) (lf 1433745) (lf 1433745)) (node (lf 106114751733905) (lf 8855446078252865290324) (lf 106114751733905) (lf 106114751733905)) (lf 8120967257) (lf 3424553)) (node (node (lf 172041) (lf 963864884297777196) (lf 172041) (lf 172041)) (node (lf 11732417495893667069982) (lf 136355146301546) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 13134604253569890156580) (lf 3424615)) (node (node (lf 55528894308389) (lf 9150593965840568942644) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159877) (lf 8191246156226359771144) (lf 7047159877) (lf 7047159877)) (lf 131407411962027) (lf 1053942377423388726))) (node (node (node (lf 9463472261) (lf 9150593952646429409308) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350181) (lf 12885639232) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237781) (lf 8781695102167609573408) (lf 121510599237781) (lf 121510599237781)) (lf 16712130791)) (node (node (lf 1187981) (lf 1116985074618499112) (lf 1187981) (lf 1187981)) (node (lf 134152566636692) (lf 1117010363385856086) (lf 134152566636692) (lf 134152566636692)) (lf 12765696389844702937114) (lf 3350935)) (node (node (lf 88521223397525) (lf 9150620983040286703660) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 5903624711100845686792) (lf 106115691323553) (lf 106115691323553)) (lf 128108608413863) (lf 3359091)) (node (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 6493920523659648335884) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 61030076833871) (lf 15033491552))) (node (node (node (lf 1368199) (lf 7084360464600666636328) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 9150666030031676768320) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881991) (lf 8191246172719034187814) (lf 122610110881991) (lf 122610110881991)) (lf 1007723)) (node (node (lf 3557007381) (lf 9150395803058917769260) (lf 3557007381) (lf 3557007381)) (node (lf 4362526773) (lf 131948912345178) (lf 4362526773) (lf 4362526773)) (lf 15034212558) (lf 3457357)) (node (node (lf 4228112407) (lf 8265006135112823734324) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8781325793804024987656) (lf 14161633475) (lf 14161633475)) (lf 66527500755045) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 8634031089679745056822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 7969876226739257507860) (lf 7449731147) (lf 7449731147)) (lf 1076488969238724782) (lf 6641584557038233780252))) (node (node (node (lf 1400971) (lf 7822284270745919422504) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 13691027532) (lf 16040583343) (lf 16040583343)) (lf 1777753) (lf 3326223)) (node (node (lf 3691241495) (lf 8486367059599694495788) (lf 3691241495) (lf 3691241495)) (node (lf 532521) (lf 131956428636256) (lf 532521) (lf 532521)) (lf 1013431976714764448) (lf 3490139)) (node (node (lf 123156108116112) (lf 8634031088580233429044) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217821735768159698950) (lf 7010510420318724866056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132506789404841) (lf 810742499986800684)) (node (node (lf 57727649128457) (lf 1116992771199893558) (lf 57727649128457) (lf 57727649128457)) (node (lf 16175079631) (lf 8781370837496880168982) (lf 16175079631) (lf 16175079631)) (lf 1085498367919587504) (lf 6715425576528734748700)))) (node (node (node (node (lf 1597573) (lf 8486367050803601473564) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8855392024062220468288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 8781695096670051434518) (lf 46734814781461) (lf 46734814781461)) (lf 958565)) (node (node (lf 1433735) (lf 963862685274521640) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320616) (lf 1117009263874310228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123709622509781) (lf 3457325)) (node (node (lf 729097) (lf 1008900880974168108) (lf 729097) (lf 729097)) (node (lf 12953575599) (lf 1103463281961631756) (lf 12953575599) (lf 12953575599)) (lf 61029942616103) (lf 3441003)) (node (node (lf 95119098552483) (lf 1116991671688265780) (lf 95119098552483) (lf 95119098552483)) (node (lf 1477237858288320580) (lf 8560199052099731406856) (lf 1477237858288320580) (lf 1477237858288320580)) (lf 1071986469458690218) (lf 12214919222))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 1035933474257403968) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406036) (lf 7969759141945038684196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781943)) (node (node (lf 11879587985) (lf 128654135607336) (lf 11879587985) (lf 11879587985)) (node (lf 4228309015) (lf 1117010363385938006) (lf 4228309015) (lf 4228309015)) (lf 15101304989) (lf 3211591)) (node (node (lf 121506572181645) (lf 131952938975276) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624206496) (lf 5682272789415183171592) (lf 106115624206496) (lf 106115624206496)) (lf 135805726941383) (lf 3408249)) (node (node (lf 88859811120685952419553286) (lf 8855301946572114755638) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 182524098199564) (lf 7453151215494289850380) (lf 182524098199564) (lf 182524098199564)) (lf 13503516619794991923246) (lf 136348502524004))) (node (node (node (lf 756683911430455428) (lf 810740298614734888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228243495) (lf 8265096220299510841420) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415255) (lf 8560181070686570725444) (lf 135804250415255) (lf 135804250415255)) (lf 208915397509180)) (node (node (lf 99516339626131) (lf 7822239236948668891180) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362526761) (lf 1117019159478976602) (lf 4362526761) (lf 4362526761)) (lf 193520556818520) (lf 3424597)) (node (node (lf 53328528793629) (lf 8855301945472603127860) (lf 53328528793629) (lf 53328528793629)) (node (lf 5704884293) (lf 7231844327605877866504) (lf 5704884293) (lf 5704884293)) (lf 7047274537) (lf 810740300963545128)) (node (node (lf 3288670247) (lf 8634040096878999814198) (lf 3288670247) (lf 3288670247)) (node (lf 1695947) (lf 8560262109091584475156) (lf 1695947) (lf 1695947)) (lf 1657386792662138928) (lf 756690506016423964))) (node (node (node (lf 112711552868493) (lf 864783494143279144) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 131955086458956) (lf 62126769446957) (lf 62126769446957)) (lf 5973401685) (lf 3195163)) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819194011) (lf 15435874404) (lf 12819194011) (lf 12819194011)) (lf 7181492323) (lf 3375457)) (node (node (lf 2617548835) (lf 963869282344288308) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 7969741112153366380552) (lf 127008023109831) (lf 127008023109831)) (lf 131957033582760) (lf 819754097288069172)) (node (node (lf 92919941079177) (lf 8855491097756464660534) (lf 92919941079177) (lf 92919941079177)) (node (lf 16175079569) (lf 8191102048734865047574) (lf 16175079569) (lf 16175079569)) (lf 974931) (lf 7896017197248293535772)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 8265105220901695832128) (lf 15772016811) (lf 15772016811)) (node (lf 102762974708232082422267924) (lf 7969786161343779700768) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007253)) (node (node (lf 1187857) (lf 1053934678895706152) (lf 1187857) (lf 1187857)) (node (lf 8855301943827363070096) (lf 9150639019429028773972) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 123159866687700) (lf 3244337)) (node (node (lf 85772310036618) (lf 1116987273641672748) (lf 85772310036618) (lf 85772310036618)) (node (lf 1581121) (lf 1103509461987557396) (lf 1581121) (lf 1581121)) (lf 108203214755541699262988326) (lf 3309935)) (node (node (lf 95119098552453) (lf 126455917625396) (lf 95119098552453) (lf 95119098552453)) (node (lf 58829979623499) (lf 8560289124092278980616) (lf 58829979623499) (lf 58829979623499)) (lf 15906726093) (lf 1080980467862077524))) (node (node (node (lf 13221666949) (lf 7084324435803647606824) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 12885721152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 7969786164642314584102) (lf 1761367) (lf 1761367)) (lf 8121147481)) (node (node (lf 10134659219) (lf 7527082324569524437036) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 126458199326806) (lf 135802505322663) (lf 135802505322663)) (lf 1826911) (lf 3342663)) (node (node (lf 990878240020267148) (lf 819754094939258932) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 6493929528659879837704) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266394310) (lf 3506553)) (node (node (lf 127005338443943) (lf 7896125297933001785398) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906480331) (lf 8781316788803793485836) (lf 15906480331) (lf 15906480331)) (lf 132507192058031) (lf 1117019160485757030))) (node (node (node (lf 92368641532038) (lf 98967321215016) (lf 92368641532038) (lf 92368641532038)) (node (lf 11879702695) (lf 117661435084876) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068439) (lf 8191327255104513048646) (lf 135804653068439) (lf 135804653068439)) (lf 3416479)) (node (node (lf 117108525670533) (lf 8633895976193365557292) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623145) (lf 16107044954) (lf 8120623145) (lf 8120623145)) (lf 193520556769312) (lf 3359063)) (node (node (lf 53328528777233) (lf 7896125296833490157620) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 8191075019440519381000) (lf 117111747289283) (lf 117111747289283)) (lf 8121032805) (lf 918826692020633640)) (node (node (lf 7046766631) (lf 1008906378532306998) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 6272613643467817746454) (lf 13893198023) (lf 13893198023)) (lf 16175194349) (lf 7822194192156302082076))) (node (node (node (lf 7527046286980976582794) (lf 9150449844055423057960) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491159056) (lf 8486466160781729382484) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 729175) (lf 3195173)) (node (node (lf 117659959222406) (lf 112161729380396) (lf 117659959222406) (lf 117659959222406)) (node (lf 1392794) (lf 16107044964) (lf 1392794) (lf 1392794)) (lf 15772442819) (lf 3490145)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 8560054936911655288840) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1925227) (lf 1116991672695062580)) (node (node (lf 128104447402121) (lf 131953610063926) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429406352) (lf 7305766419586253045782) (lf 131956429406352) (lf 131956429406352)) (lf 811091) (lf 9150395794262824747036))))))
set_option maxRecDepth 524288 in
private def p23156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d20dbc047036d03d602280f48553186c154441f8c32107a211c6190845108630c8420883b186420e421980ce08621d1c069074512c632884b0895b1944256441b8c32106a38ec8f310351c3e1818c648a23185c28845098c2e1422285c6170a151c1e39d87308e031cec38746e38e761b8a361c73b0d851a3e39d868e8d6b1cec38346818e6a1a02332c7410cc91ace35a86b28d4f1ad435346998d6a1a6233ec6b50cf91bfe38086fe8ddf1c0437746e58e021b9236dc7010db51b4638086d08d8b1c04362467b8e0219ea38cc72b0e311b3e39586ce8e131cac38447138ea61c4a386c7530e191abe35787208e231abc38846f58dea1c7a379c71d0de519fe3a1867e8caf1d4432b474d8e9e195a399c74d0cad1816399860499e7011c6794ce987b233a265fc04f197d33ee3288cfa99a712ec66946498c621922664c06f1991321e0288c86992302d46484c9f8172327a040c06b010101f6035807c838f013c0e343ab80e20eaa1d7c071075d073e02781ce8397013c0e541c9809e07220e6c04f0399088e0378222886f187c21b437b80a20dea07fc04d01fd017e025805e80ff01ac03f40fd809a03f207dc04d01f510f630f843c8873187c21c44358c3e10d221dc61f08750abe31082ae8c8f1874323464b8c3a192a639c06d18e5047e036811e86fb01441be437f80a20dfa1bcc05106f119163178644995b0d246564d45806a329a635c04f18d5350e1e1865a9a8309bc68b40a98152085a69fc4ff005534062cf865a8d2f1cac34b40f9809a03e2349cd010d2534f600c802706f534ee27683fe870301441c046ad8dea1ab2364c6af0d91016e019805a9a73231448f82e711d134de0fd80b7009e017a69ac17d034d34ce01a8c888cd700cc64440898cd60222698c0bb1a5f0f6404e4d2d817633e2695c5ed0aed018601a820700c1016604e801100b134a627184689a4f19dc35b4ce9809e33a2350c6a1011133ce1288cf29a4b02ec691c06f04ba02721d6c0710759348605b809c876301c41d84d1f809e097c04e44c989aa1322337c66f011119963328088835b06b40da4d1d8bda0a7268dc32504fd1a8635081b68d571c743554d198bda0a6235fc6af0d7d33ee20384c109591ce60278738842b019c10a4ce98a5e0dfa65fc25f038d1d260268cfa8cc7198c36d473984be33a2374c7490dd11b5639d87388cdb19b404446918e921b52054c691197e09e2017c02f0152329268bc3dd0139323e0188c8e80bb00cc02e4d1582f6146c0dc46878e6a1a1a67ec045011233f407a4cef817213b40b94abb888a2aea13ec6931a0209f263fccef04f91cbe302865718fe1cba689ccb10a151d2e3a586569a17019c023817b1a16085c3428d118e861a4a350c6a10d0d343e0b483389a1b011c68546698cd2022235cc7350d711a2e34586f50d79342e0bd81b49a130cfc222836e9a0f00cc6534d058062329a681c033191d32660198c989a031d0c34e4cff80e20f5c04e46718e6a19c267ec6710d431cd4334465d8cba1a8233cc71d0cf1015e02580568cef1d0c33b4667811219dc3a1866699f702fc07c46738ce61c743444cf987b6027267bc65d0d1533d613582ca8e2b1d2438a41ad8d16022432e866c834b069400a81ac99e705ec0d94cf184f233be044869b0e821992676c203067133ae027826b19d305f40e34ce7809e09ac0be81c88e53175c330c6610e51339601a8c8e8c93187c24c8648830b061430946638cc61cfa46dc2e111b5338e30f865a99c318942aa864099a3190430a865f0e6d0ab631082ac8e8b1d1432b474799b2135a223c62b06da111a26dc65709b633443a34cdf8c66333a66ec16319b7136466cc6f90cbf197c3a386568c8b18743224cd782c6136266accaf0055334e30e84090932038421b4cd18e921be2667c61d0c911cc639886048daf1cec36b4ccd8c3a15b4317864699971b4c373c7530dcd19162b686448dbf1b4c3a986de8d471cec3514287852a0a1c04e44498c5a11ec07984489993099411144018e721cec37d43f987f202442004cc78c3211cc201841a998b0bec17f845980de05fc13382228197117422c80ca80bb012c102805c998712d40b74cc180e20f7c1a483b085571884155468384fa1a0c65fc7410d3532f6048816e99771aec38e867299730dec65bc5230a5a184a65ac095013200aa659c6170a2232c632b87070e761d2a657c1810c2532b602883df06f10fa61f4809c995718343088466995302c40b74ca7816232960258058994702fc0734ca18b4e196a326c61d0c99327e2728c9d87b60ffa64dc57d0aee18bc324405b809602cc100805a9933012c102805a88d7098c2e6446588d6183c2324c9789d6196a64ac46708ca18d464943a980e20d0c1d44c9387b201441a0837a99230f641ff4c8f809602d402d4c8d89ca0f6c2674c8b80960f641bd4c89809602d402c43a9877a0f5c1d44c8787b20de2642c4bd0cb5320e328839f0956320632b86e718ff1d4c3a24c7d8e6e1c163a4870498f7194463cc2310cae1a5c395874c98ef12d432d4c758ca20e7c2584c738192047a638c6110c1e151429f826d038d23ce182830b11e5206e40d83030fd131be205840d005531b613b85da98d7060c13281ce98d3194426084070955319e23c8c6298cb09dc11846418c2a1902631c36d072d) (q (ReplayFast.packedGroup 6 0x2fde04c8db909a12f1e0858b388ebb2fdc3ae4b2f8ce62cbc086810516592cbe026867300962ce40808b2e8ce7044c0878107178d03d60dc867301e92fde04c84ce8ebb1d7430e8099011a0fec6b1877d813202341ff85a307f51d7630e849f0c62191c3ae808d01320ffc1fd872b1a8d1d7624f86310c8e0134028846d009e18443be8099011a38cc1ff85ed0a9215cc19c875d03ba01340258b4b020a2d7a3bec04f009a012c5bc810717ed1dce028804f009a303415c8c4e8edf18cc323418b8efa1dbc0c5818f0ee5309e14681a698471d8c079875a9833306416982dd0ead30663ad82e90eed1d9e027804d05951d7600e800f06ce014402787670ec21da43b5875d06b6058c6138c190a36308a73dc78706b61e2a73cc04f1cf207ac0f38c309cf3013c0258b6d03c62d8a73bce531b4538ce04c808d1c6539d606984709ce7081c02f4e71849606b2737c1771cdb09640da4e6b996a0dea08dc4a902350c4e0a9825b062539a61a886129ccf09440dc4e65829e03d2411c62119410b3607d82cc8ff71fec06780d310451fee3fd80d112d91df6732876903161df2732c191031a1d5a731c04d01f6007c04e4e61809e0724010809c9cbf18943204e5d8812396e31c86129cb30d6c72bc4f50a1139561ac855f0a11394e241855b1ca30d6c6db4e4f8bfe105c2874e4986163922726c13d027600dc03e4e4b8a120ed4368870a9c9301d41ddc7330d9e0eea723c5ad09ee160a722c113022e137a6aec07100de3572721c5770c8d390635a87269c7f130471a4e3d81a238523c0c2d30f0138ee0c685109c7317b419c4e378c5e191a71ac0f317d6044c5a54e338bc20ffa718c299067138be6dd84709c5b126c6dc4e2380e201ac01180110b3e388a715c35d0a1138a636d841a9c4f0e7c6344e258b32166c2ce85cc9c470d9c1e346a58e121a92709c06b00de0a347094e1d80d601b470e4dab8966125c6d54e21879e16d437a866c9c3f13d42854e1d896e05a409e4e1b873e12aa70cc4871c2f101420e4e15880611dc20e45218a42184a709c5a504851ca639487329c231ccc38485089c1f1c642c245d98e6619842ec4e0d80b60ce2331c6630839382e04a808b07fd36866d0874a9c1336ec20d4e078c2a190439b8e058e0a197c2fc850a9c0709940c181c89c0307d469a4dff84be05f40fa81c8807700ec03e4883911e0d644414dfd830e184a6fdc6e90df213626fcc17d03f207226fbc4e309a137d61e7833f0a360dba6f9c25702a619a26f8c3e706fd310e0138de118de039a5c2cdf1170a07746214df183da075c0f58b7a9b1312dc24b84091b1137be27a850e9bdb379c04e806d05fd04265dc8109174537ae01e80ea9bd314ec0e745b38b0216ca6f3c06f04ce02726f2c59f0b2d2d3e5a78581168d378e020802a9bc313ec6efc6370c2537761248179044e085a6edc09b012237660e4801500ad371e06280fc853f0f7c6e340ad815a01f214bc29f011e0a5a6ebc31505f137566b083389ba713cc2854471880611c420e4dd18e1a1c0a6e7c4b30cb503b6259843481d303b400980e89b9b030408f4cd78dd21be466b4dcb84ce0c726e4c59d0cb5371e1a4837a9b8b10d46e1c60f199d1c5e35a871686d30624155436386c6005c1b44dc184ee156c3998dbf8cc2176a6dec0af00f936ee36d874c9b7318c46674db78d221c1428485ff083536d6348841a9b6718e42364db18c720b226d7c2910bdd36b639987190b0d36ae20484369b53188432d4da7843a0bfa6d2c1690669368e37c84d69b431b5c20e4d9f85220ce233ec67d0cad36760ce82aa9b37162c32d4d998c0e196a0b3c1670139365e24086409b2b0a3419c4d93843a0be26c8c17f0445363e07082ae9b1b0a241994d8b89ea161a6c4c0e1086d361e20284b09b0b011c35e86b919ee19a400381b48ccb01a41e7866499f302e467c4cbb808a11143988cbb01e9360e27c85949b0312dc0a04d7f818a03e26bec5a7078d35ee1018d1880c302cc030427d844e05e413e4d3f8532026c1fe45378a0234fa298c5310a6e184a671c4b919c535e625d865a9aef0d341a586129aeb0f0432d4d7381661d026b8c3d906f535be1f3837a9a3b02ec68e4d6d8ba216c26b5c2b519e535a6026809c9acf17ac32d4d658bda0ffa6b1c4b90cb535861308d2c9abf0aac0764d5d89f216626adc43f01f53566289837a9aaf03ec01383789aab0d141b34d5381f2004c6524d518582184a6a7c24b0a2e174c2d843e984de0fa26a6c4b9086d352e22e83789a930f641fd4d478bce196a698c341089e0de268dc02906c9345665781a69a17187432d46838496145c2e986830369342606b81990055330e65781aa997309bc632c3e7013909f6124827d042d1b9601282ad0355181637286048153019c1138179015123ce0198056868f02e40b74345868e0d14309423d847a196a40dc0b907f51d4e1da86d10e991d460198ca48e9f1a1c67940a9849202a20d6c04703591a8602386a08e87014465c47418062329239dc24d1a351cd60248d148e630f34684472b897a330a390c0511a611c7e1288d0a8b0f193c2c345858c9e16122c1c64f0b0512be32884ae89571944255450d8c2e1432287c6170a1d06ce02381b2842f019c10b411b80ca046a1d0c06907410dbe024836e8373011c0dc41b5808e) (ReplayFast.packedGroup 6 0x26c27e0c17302793efe17282ed05a626e27dec6510c9e2b6a78ccf19078d088e12e82229f170c047c54fbb8e8a1b9c63a4fb985aa1e5a7dbc2d30f253ed61698a009f672afc2a58e369f6313046d18c689f5f0c0418388f69e8712447a14fad8812126421a4fab8a8a15047d4c3e706f13cee18a8dd70c723cea7d3c65115b93e9657d835d14e93e8e0c8830719653d763288f5c9f4318cc7c24f9f8c6e3cfa7cec31506693e6e37586e308913e661a183ae9f2f1b8c3754f9582323caa7c9c62913f533c61278cf09f230c0418388f09f1f168c6854f8d8b4a196a0e1c1c306360b127c5c30711d53e26351860105513e1e18389389f0b3cec17c4f8386020c1c47a4f818c6e13f43094f0785da3c1a7bac6110c1e3dd27a7cf4f1eff030417f4f7d918e0c0c4a74f7b826210ea7bcc2ff05f6099c1114ecb9d96256a7bbcc7d0c813dd60e285489ee31a8c35a82a91ee2143a4e3c2d3138d3dce31a86129ee30d54066843a9edf186c54c8f5112193db630e86330c253b3e76789749ed70d6c7b4ce591c5338a43854aaf880a100c5574f6785aa27c27b2c35b1c113d8e1ae8e089ec3120c1ad841a964b0d6c5924f5f85e6256a7aec4051c113d6e1ae8db69e530c540e08f289eb30c1c0c88edb9db61d2a7abc2d511c53d461838f509eab0c1c1164f5386061d3276fcedf13493d460c88f209e9f047c17f4f4d8c62184a116c64f0459362e1098d8a9e4b3c94385484b831e212a7a5cdd7062a18cc79d4f498c660b1a546c48f15193d1e18a8f4585220cca7a1c16319b13d0631b82ca9c1318647044ebf8c323afc3a64f3f9bae0c5479d46038552180c667864708de152c20e8f030a153afe36d8ebe9e7b18cc79a4f318c6e3cc279dccc9058d3ce63a586b50abe396279bc2db12a13b3e16a89d48da31ad475d850a877300e4040422d86ba18643a6874b1d9e1b4435a83b9045a2cca734c34f1cd13cd62b986469e673aec7904f318ada191a797c30b11a13cb635a8b329e570c5417d4f298c6e0b1a793c0cd1e491a9635282a89e4b1b6c2114ef18ada3bc26ddcdbb08453c8e2018da087570d241ef83aa955310142018aa89e43193c27a8d129e3f12e41de83d7086a102c1d84f1d8ad215544544f1b85c2251278cc3d707613c5e17089f6880310043204da38dd2368a78ac01703513c4e1728a529e23100c3834f0f881e00aa786c42308360a9c7274f0b8e261c8a784c027002e03aa783c2f312a13c1616a89e09e071b6c3854f018aca190277fc0b907fd19f637f84de825b19f40964efd8db6108277dc4f30a9a384277cc7250ba93bde2378cde9deb0d6c2884ef381760a72778c62f0a7d3bbe17182cf10d93bb6323864d0c62127a775c4110c25332e2028d871996106a774c0bf05953b9e1ad8db70e6d3b9602083668def1b9c37b4ee386da1472770c35b198d3b7e52682e7161d3b76400830512b536b63278dac82c3058466c47178e2e142a76dc6b506b637ba76cc3090602207a76bc7370c813b562ad8e589da70a341994ed185aa273a767c64f09ea36b2766c62912893b2e16d89449d93193c4d24d0983423422372c0bf0dc937ce0238df29977054465d468383b61a0a74dc0b50e813a1e2d08e9a98ab3a1c62a411b829a046a72ec61f1cb934861308d209af702ec6bd4ec784a6085239dc0a70e751cd612a87348e6301243984e23896a388a762c54d1ba537a61368de88c1314943044bf789322fda761c56f06f53b06134809c9a630f946984ebf81a638526e2c6591b893af62b88e369d77152c3234eb986b2142275bc25f0399072e0be81ca8e7307d439c4e6782f6399a599c35d1bdd19ce3398b4902022cca75ac4b3086d3ace315862716112cb60888b2c9d63156c2a9856515e93abe17f823319893ab62b38565115d3aae0bb825703653aa63ee87e306ba1f7a0bfc17f034d3a9e02a88bc9d4b184c1a28ea389fa00aa294c5291add33260c18cc89d43095c15a86a09d3f02c402f43e187c2133a74ec59f09fe0e942ca45c782fa073a2e2c5c50136171a74dc21d0481182630686090c2207f40c2825f039106560bb81b3032a19fc3424bc99666041c5e44e9988ee11ec74bc48115213a5601a8ca49ce702cc7394e6d8a3639b23b9c099012e168c3b94e93897a0502748c4b908753a3e202841a9d1b1be426f4db58e6e10146da4e8182ee3a0266cccd909bd3a2e273865a9d13129c25284b9081210ea630c5e70af9315e1c38c0687130e241c78b8698ab318462a839518ad31861c8839318c13a1e1c3838d0716316a742c17b035934361288d0c9d07026404683c10f7a0ff21c1cb9107062e2a740c1d31ce139fe308860d08d139f63108c848a8f17a42be45438a8e18342a14c49974e05145d147bd803a003c2d183648f470644288479f803a003c1b38051009e01343cf87b50f7a1e8c1ad836d180a0ae46244e33854e14326b2c4f30a112cbe026804b165d313e00e800f06cd31063188646981b18cc3b34bf78c622e3e028804d081211a23b9c59f0b911dae028804d00962e645a58441171d1d763ae8051009e01340258bf708ca1dac5cc8b4b16f22e3c15c844119be1e223b5c75d199e1d745fb804d00a2119404c808d0c5e18cc3268c0d0ed615cc1ff476b8ec61d6c3b5836d0ee5303604c808d009e07740f58d651881))) (q (ReplayFast.packedGroup 6 0x64467d82cf023227ec79e82ff116e084c139823098d30e7c634897f14ef06444744a2b86023f32462c6ed0c2e3e0c64146b1845a185c0c38f830d6228ac46283011e8528ae7c18187045a28ac3584a058c62185c25d84991f5a192c1aa8a049457185c7c1900e8d63185c3584a058a9632c2474c3591bdd1ac64a68a05145623a418387330e12408a116c4ab030e3e0c3588c7b045a18c453b8cd320363fda53bca771e6a3ff26fdc47b09b337ec634422d8c2e320c30b8163045a130423d8cdb09b20c0c37c89330dd2389a116cac1122a0e7c181822d1fa22a0a641ca5f11fe13046414dc18e120da45994cdd819a06241574c7b8d6212ac63d4cd783f2191a641c30319b931ee56f82ef11423cf416c89e68d63061c3584753807a34d2358cfd11fa912ae0c38f8309563d5466b86b10c2e3e0c6e088ff126623441cf8faf0ea60d541ae8c8312191ac630b8c7b11fe24cc48a86b111a131ee30b82770606195c3a286990dce40e481d89a51582064467d903718f540ee30b83030e8a1b9c1cf8c6905ca25fa81cc96714be064467d870f206f04647fac21305fd335e2558cd712413d5637686171f06283447b8a2f149a256c1cf8faf0ea63d541aa8a1b190712ec7d646ed8c2e28345128a2f149a256c358c40709823ebc64144ab8c2e061c37684ab19a6185c7c18ff50d6223fc7fbc933090e24327fac6b1124112ae0c38f831fea3fdc47f8933095624527fbc5d11f060c0c7fb90389feb2ac4490830302c611ec66c46ed8dda334c7eaca0d145e293450d8487890e332a376ca0d144a28bc52684ab880e0e7c260847b0955061e25e8f8f0dda2bfc3768187065b28fc1728998830f1bb40c38f8319a628fc1968e7795322bec30c892d1ea6246636d8ffe865b2464542830302c6186419646ed897a3e3c0c386ed0c2e3e0c56f893714a22c341818f530e661b6c3848e77135206446f783551f5a0d6c5524e7799a63ffc55246b38606185c35987328e2f121c73b422989ea175c114822f0e2e16122ecc3030c2e195c34c870f0b02176266bd03713151bb637686171f06335c7ea88d11f5e3d0a7eac6ed1b83185c7c183031b81335e0c386ed1f06335c669890d1ca6334c486848702c63a3266bc6170d630c0c32f86570d621a647fa46f185ca262a196c65f0cae1ac434c832c8ddb28bc52688f70c2e061c3768fd512b51bb66698a1b055a033470c86d90d671c2476a4187830e046425e8f8f1f06335c51f8aff125a2ae4569830319f61bb437886ef0d2e1acc3a6861b1fea2662640c307190140de30b8add1fab156c7a84cdd82c611ec66d4cd7830e185c08c8f8319ae3f5466e8faf05ca40da66bc915124223dc23d8cfb0982335a7eac617097a3e3c7ea903720731ccc32f87450d2e1ac4373903b1feb058c196c277065a3fd481c503b95be33ec562503986d21c3a81bca2f144a32066408cfa9fab0c0c5178a2508f63f52397c4f50e5d33764bf847b0c2e3f3c7e68cdd12b5061e7bc82ff030e40dc7b68dca9f8b0b947e250379ef2009430782ff199240d46e5458589ea161281ac0fb059540ce180830711d932c63278cb11cad27b616989ec959b2b343278f42a0630d6c7ae502f86b6394c02a901ea05b158c7b44ef98ab6394c77c502b86b6156c2028f689c1f1ccc27a8e0e945328a4181891898cb0144632502988423c0c72b5027860e0644812c6d10e95408e1ac8def032223a2800c4031ed125564aa900115922394241902186b60c1c7ae4f9194122b2451c4f2d9e5a1d2a4aac955090e0d6c7c88f5ca03f1b041cd501d8e161b141cd501b8c2e403e1818f429b1706348074ccb873e0d747478ccb0db2046438c8d8b05fd406650982ef111d405e1a28364a02b10142418f6a9d330d7474c4fd386023f4a7cdc4071f3540467bc82ff004a40427cdc4c11f3633ea809c6e70e05404601484131bf9403e1ae8e8f201b3c0c2884a1d8c9e18641ae8b330e161c2436d87330836100c50e500b819a11bc20e500988ce11a41f284ce80fb0054012807ca00f04ec09e9005806e03aa801c97f128a3f3c22450019592251a7a9c64f1ea53fd6186821305f13e5e7cb8c689b471b6c7fa45d984ee0c0c2ec44ab9b4612aa7ffcfed1c313ff650682ef11113fee2078612875b0f5c1d64ff98dae3fd27fbc1191fe53fd67f6841c8e5309dc3944ff3998a0aaa7f8ca4d060624ca7f7ca2f0606248250eca1d0606243a7f6c0cd055904fe09f89749fd718647a1413f890604fa03ec0eb00f91cb637f872c9fd3101c26084489b970bfc6e582fa8e471c343914fe782fa15127f2ca691f4e2b2a4fbc2d513ed3f8e0698e18827f101409f839f13492b26202839f090604fe1ab841b076a1b3c36c40ab94ce2a445648c7515d101f609d813f015601f27f0cdd719923cac08e83151fbf0b1c162863901f53e9e2028c749f07193c7d349599f06256418188ce9fb7124c5494a91959210145484e998806382274bce970906124c74c8a809d2f3a5c2448fda9d2f3a5c53e4fdd80da00847bc4fdb88e62aca7ecc31501f60b127ebc04b009e083a7eaccfb0982368a7e9c8bf0606251a257c4d70dee12ba7e8c0e105593f3e4c584c112fd3f364ad830311a120f6427830310793f2e0158fc9823a3de27e3c91f19f6244a7e2c2d305d221827e1c6290c4e) (q (ReplayFast.packedGroup 6 0x241406c8b0f15c21014310848714f2180c2388b10922b103c6f049119bae0c546648f850c723f62482c0d9154d23ee181903091f30b6c46f48eb9c3e231e6d1870a8e8b0d744258cdd08451616729873684570da432a42298c2e08a432f87451e421c9438985d7044e1612114c2290e4a1c1438a8e1f04561612462c2d313b512ae7de8617095613d44988c8115b512ae25583071f8e231447044ab8e961d3425586ef19f62792462c4ab0dd5212e30b864f1e5919563208c7d1c3d180e2d18c84845b0bcc4d741878322212a09fcf031bdd04ce7148b3281b304fc57280d9027e2baa06cc13f02660364492863109ea193c30b90271321036606c8133027e334c3768187122e23e43018904830f18c430b8187055606247994187845a061a263c0890de6131a301c48b199508b6181848b04590366099813f097a3e3c48880d91e9619244918603118e231432a81910c6213d432786172049180e4c68a8f060e180a463c98105a6277a462c8fb060e1956462896a81b3244409f80d9118e0b9447540d9922204fc25e8f8f01b228c4172898c81b3244425e81330c6204fc32a8409093210dc06c900919be03e232ac6550c9e185c3998709122a064476a896a924f126432546038322180a488c4bd1f1e04cc09f8cd30dda24444934923922e248c4628904924f12f47c78aef06d2245630b855b1e4124460c38911122e231449149118606289c51888c5880a11c2301c6170c9e3b6a238c55b06b6122c7b4413389ea193c09f84711e96180c4628471027e18747f982ad01c204cc097865b067216a42f4864d08de2b2c5348ccb1525231609f84711e96231432784f50c0523ee4c08307122d180e30b8acb124a264430183070e95231625e8f8f027e0aac1568189019a038455a8aef1526385436c87091c3e3b142a58e3715cd11c609f84710da11c1e0128fc88da328d417289908cab3e2c7be460393d22ad4383899088e33f4432a8617027e11c430183030da218cc15581891e42152c3514603922e23e430189048da304fc32a84710c2e3d4c37786d10232372a368cfe5152511c62388a108cab3f4409f865512491a8e24f864a8cab04fc25e8f8f146a3fcc08c864f0c2e3d4c3778aef055606242ec8a931b0e2b2a301c91108ee332a238ca1f08ee08b2150c4ab0e9508b65138ccb140d061e4828303142104fe0c3813f045a1bb47a5899905a627c2139c2d313a1061e7c1813f045a1bb40c38f4b04e60a8416989fa8543192427a86170c621d2c35182a10da2064447d42a189ea2484545819101a6180a139c9a5118a262a116c187027e3d2c139822d1f062ae4569899913e2101c260861b0cbe1952139c273030e04fc7a5847109763e0c30b865f05421b8456e8ac11fd227ea150c4f50c2e197c3a586f9124e0a84260847b09ad0a8648a82a113b9249e49089e70543064415086d10c1e3dc2238cf830c2e3d2c3a586d712aa185c3a586d709ea11c47f1892692ab2b0473a8aa0924f2a0c4ea8707880e12ae150862d0e0d11c655889e715160a843168f1084e7185c0c3813f1e9609cc764897f1316101c32f86e1200509ce30b8187055a03340708f8308e22ac47178a8a830f04fc0c386ed095609ca47fc56300aa407471d48c98d8a1c2a255c13f030e3d2c46484aa91f718c432386490a96405448644ab8dda08c425588c58c62192432389750a964052376c6311fe60aac1568647025e181619c833504c235ea0c3c187045a09ce4968307133108b609f8f4b1fe6181415582ad025e133419c805b15a62ae471f89f0830f04fc7a5827308e2061c11646558dc21122302cdc701fa00947bc422d846213d437686550ca608b4183891511c6101c150862d0c0a1122116c97f12ce101c1cf8f972005061e1398471046209cc238813f0dda12f47c7822d1e96061c46288c9860e0b4c47148c592fe251420384490dc21c142ad8e1e830f231415288d104563af40c348c590960c1c0c6885e9097212c46846ed89823f3c183891488e3133409f8f4b0c3a3fcc15582ad0232371c0c480cd02660384097865b0672016c37684710b5217a477646ed958238fc4fd44719f1e1bb42608cfb0dd61b5c2388e3513a91bb65418ac51c321b643848ec51f66387a139c27309551ac625e8f8e8d332614183891a8caf261c183891c89572484183898a84e70ab407080cd055606245588add1516385436c87091c3e152c7764231934a0c1c499422d93520c1c49b418791a2267c2a685ad04523c2c2c2413f9f06061c09f822d046228fc13989990c363d0a139c231147e09cc6698e7684e73e0c13989830c362b32139ccd31fd62a12118d033145208c418188c911f6249c6698ac9120d08c64a88cd31f22284a116c187027e28fc5698a6f15f62ae41cf84c102c637ea09fc6b10c2e3e0c0c384ab045a08c41398a2b0e661c2432b813f134a24cc58682cf13f60d6479e87a30ac622da09fc187095608b435882310c2e09cc5158f830e661c2432b813f140a2b24486413f8d62061c255822d0462185c1398a2b1f061ccc3848657140a29dc09f465792ce29d447f81911bde28141ad8a5a84e7061c255822d0d6208c4526895b1f5e28144aa8a1a84631bb446286171f0628ac3a286e7046224cc71389148463185c7c187330e121d1437386570d3231a44d28b0d1582) (ReplayFast.packedGroup 6 0x4fc49887c514e62b6c1ae84051d1e1b5c1b48169066e24c42d48da90e960c1c4d143699f7a28c209fc2a100fa0aa41148369199623f41ad813f03120644155896486d30a84154807d045202ac1b481691fba12dc3d58471066f0fbc1fb8287013a0c5c19b44718b5236a448f8a6313120c1c0c8884a86d33ef41b48ccb11fa23ec50543698c2e276c48f8a630e96212c36b81910e8a2622150c07d055208a44858a9f14b22a241cf8359076a1b3435a82a11bdd0aa603e822905520da454f893115b640844d14369855202ac55383f115c210141ad86b3027e0b8e49a8191134d0aa6310860305522a7c4988adb1616156c1ad8e8f12064032154c2a9154e02ac5708405096e36a40b483c31d26033420e86d90e120d6c1b48dee85532a9c1548931149623ec56d42a9954e0aa42d18e7d15c22564818413f827e3a3a154caa70552247c815893485533ef4154830314562b82154ca2d2056293a114ce2d015501f6114807d05522c3c5708ccb14f10aa61148aa700fb01f405584b71a1616a40b4861d0267359c19c407d80fa04cc1718aa11f4a24cc11889a51d1e064436c86dd0e121a9c287860105510b8e7c18a6115562a1c34c8e98826701f405584b71a1616a438380fb0cae293416c89fa80fb02ac25b8d0b0b5211c4099807d05c6332c5018fd320610b8e5078969059e272c79e82e3111501f6203807d023217646658a0d12ce0b3c4e48f3d11120d6c8164133826629ec4878a5d12ee064450e413394ca2484545898b06ba100c0c8813288e302ac25b8d0b0b521c1c07d865708e2231c5418ccb14bd231e03e8119080e17646658a0d05b2272232bc6331f420c6c32382ab059615b46fc45d9921a296c32b8c750dd61ad4474447194ca2ac4545835d0806106c6e086d880fb02ac25b8cc51ef20aac03e4229815608a41f88b0f158e2a9c58884030d650a860c48191055625ca114c0ab096e3e3c6858707054217647a584711b8e08a44634903880a106c36c86611eba08be11785da918f2a844998ac1161a27ec202862d06b6156c079841b1b6e1b64370870908960f0471d836d181222dc2b88b02845302ac15085d9096e3e3c11446ef87d6134a238c0ab02d212dc7f99006845319441148405120618bc35986ee845302ac55282290ab618bc7b7847112e9176615085d91542293447d89328ddf29dc58345d9815612dc7c782a10bb21bbc463490386b63aec7b448c794a223ec49b46efa0561762359c35b0ab63da22ecc0ab096e3e3c55286510bb218bc114c90d04522a722ecc61d202204643288617121a286c5418f53080e1bbc25885d90caf06240c882ab12e90a8605584b71f1e1acc7c182a10c5e2b745458657155a2b542018a768caf231c49042a19f063d2c05582a115562a1c23886991d7e2612238c16905560cd419c8647062e35ea150c2a11206243c48e840308e10a8627a86171516231c4f18aad0806246c32b82a1130d246e1568647019a152c1ad9028918f08a430b8ab115b2100c75e88a1031a15747a88e1f118e262a359c0ab096e3e3c5458f83145e1acc555891b0806281a359c92106061acc55684031ec929de1ad85511ed1299e3848ec494632a7c5258a7306063d8a515c4051ec9281e1ad83031c1108a62a685ad045125be1f983eb0139036625d8436815725bc06c8f3b01550366383896f140e02ae05580d905c227c2513cf67133125be06c80ab05e628fa06cc0ab01b22c023bcced112dd12ae1798778815702ac25580d915e1287e3278fba93cb18d4309898f89f63a8a166c70705f2332416640ab85da02aa492cf81005502ae255898f124a02ac25584891525249649284ab131f3f444c84925931e194405584ab0c2e2a4c4c88925080a3fe43a58303146a3f8417089e8931f12ac56540ab89560364055898e92fb01041b289118052069a055cfd1015512ae4be89e50e0e244425548eb85ea217a255c8eb128a0b842554a079bae33247ec49e5895623ac7af497d85da12ae47580d90956281c79d8a01118b0b4c4d544ab93ca03644758a0709563cac08c86510c2e2b1c4d58c81127112ae4f280d911d61c1c50f811912fa04644628407095525f64a18f9b12f9287e66282ff099a2b1c4d5893914023324260819101fa30cc15c8bf0940f03644758a059e2626aa4f2c0d915c123ae7e888ea93bf0b844f049db945a0c0c48f498383320684015491985c2273a475c0ab11d624647f089db0c2a260c2af8f511e35276e4fd82d51349260e7ab88d092ab217c16a886c9233255447580ab1fc2246417089fa92333f844c189810556062470f89190e15260e7f08621090a15642b089811996260c1558cc5055a04bc6cf82e113fd260e44486031175260617089e692ab23ac0558aa112aa25d47b782d50a9e27547cf8a9c92ab2a847f089d5092618a411585590ac22a9444a82ab198a0ab40978d9e91d702ac30a80d91f06245c47589051e723b7a491c2e7131523ae48b88eb1f0618543a586d705e63ffc51748eb9fe2245c7f78405090a0aac0c4855f11d5245e1798a1a920b3ebc7e640ab81b22c0406c80ab12710aa606982a88157241405580d90c2e3ef44d58f59161d121e4d58a53059e2802055c621120a03642438ae915220aac0c48cc50232245c576860314ce02ac8098b32922f03642388ae8890f)))) (q (q (ReplayFast.packedGroup 6 0x247a03dc07b0959281605f80fa940700a462149f780d238824f1c2b51d551a2e28d8df50d1606da4f0c6170cbd277e30b8e0493b70a2c140809c8937126c32549cf8c4e365a4e2c0bb067126e605c8d16923301b40358918934701ac03883c6920331545c489011735268607b8e7e88cf03dc23483e508cd262607b82ca930f05a46cf47458e8a314c1958c20890f121c7df8eca8a7314e4309498582d236022a2c6370a890596148889f02ca367a4c0c141027a03046f54959811a02641fd4943881e0d4a49bc6391ff50fce75983f292670bd4498c2e110c1248e2498a5692430dec267846c923f16e42cb491d8c6a3baa48dc06d00de0bfa48cc08b1f81244e0388912922f0b74174894282032f2408781011691244e1a1802a91d70bb447542178b02085a487c04d018e3c3c07e490d84d60722481c26f0b9d0f961f2837a9113040c60a484b9112212a480c3851719227e44f85ee91f70b2c474c0c70c25237e06b802a88af115c463c44d0c25227e1ee83fa912f0f6c1fd4891969a11145c847ad94d20e7c56542e38f5e1eb426087a8846308c4171488b8c723baa433c86709123f6a444ca0d06ae286a43fc88910fe2812444ca5305da256a43fc2e71ebd219e553848315e1212e5298a47143628bc6da8ce08e8b0c841918c1e8e0f0b9442f46ef8c76184a376c6ed05b20bbc43546ed93720b7443f46a785e626ea34cc42b03db2e140f881ed03be2db22ecc4b71a1515860618612895b12f46be442b90be3bbc44043f38c4a2afa19bcfb90f050c5e18b809c85c71a9c50c4231891a1a62114c07d092a02ac03e846f066e0fc411886ef05c63e0c1f9822916162a7c49889a30ab60d6c7d143f38dda10aa171c0ab096e01f4237833702d213bc37783f1097e0fac1f982310ac208a42ec8aa702322b8420284ad06b61bac35a8ed505c637ba2b0c07d08de0cdc37782310dda1582377c0ab096e11bc0b486ef09dd0cde03e8495015601f42378745066e3f744258639171e1c1a425c07d066e212c23f8ac690973bdc03e474580fa1d1424689168e8b01f419b846f0156337c7ee87cb0a0618e4383c88b1f09140e24585028dbb2a8c23b8ac28d4f11dc5114337866e125403e447d891211f4480469988fa283a19bc337090e01f42378699015612dc6858e2d0d4d1a660558e2d00fa19ce245847f1505176617d8f7910960bfa19bc07d1fa20cdc114856189162a9a19bc46f066e02ac1f584b709a613ba281c47f150110ae2458a9e866f1de41564131921611dc489407d815604c40b48f9d00fa0cdc099c2ed1e3501f609880ab096e01f430f865b0856140c2d481690265140e05581691f3a02ac118849d1f6910ae05584b700fa187c098865b066e10ac2d480ab02d212dc099442b885608c605584b70c3e196c0b483c1078610d409e8409046110ae055849d13550b3607c8468855318a44ff4131855204c419b8f5e85530bb4098c07d0c3e02ac09886030bb212dc1548dab0812037c21a82cd0c72405a166c33700fa187c09880ab0c060aa46d580df096e17642048435090e18c480b42a9866e281405585d9026201f434c82a919be1de2154c0ab096e13bc1f784d28263176419b807d0c3e02ac25b86dd0e8a3f7438381311b56102431c8e5d01be10d45c783451d4a140c66185c51bfa0be418d896f075e2c3c2b082a9135504c6098807d0b52187c05581c3896e196a098c7070bb202ac25b82cd0262050401780fb0ce504c605584b700fa1b743a287071fba176406f8867026203ec118842b086a0d7c3e58fcb038625ba433cfdd10ce02aa215c40b08563c62166c0ab00fa1b743a28fdd0bb2222475a860f059a1f2c445c31b12dd22260558fdd025e219e17d8f790636006c4b7484b8036379a3bcc12f1b951d1619b84870dbb176466f80ab096e342c2d4807d0dba0f047d646dd815601f425b8d0b0bb216a4353cdcb04631bbc11846999b863ad2300c08f06391766055807d093a0cdc5024231896e08c409784ee8ac330dc61d8581187911c61a0837c87ef0fbc1fb8dec887b083c3a8820a866f3f4403e42a18aa22c12118c3c1087901f619b8fe10542176403e877908e20d6c1188f5c85430cdc15085d9015605a403e86211fc2367c30186010d320b8446f89c510ce15846c5469993c20b7c44f46019fc202ac0b48d9f139e0b7c44842a1866e3f842ec807d05421a6430087788d3327dc4d046019f261564773864085431764055833700fa12dc3108da90b523e4c48c89df080a0a84066841d0db61cfc32085591e2d0a860b484b705420502111c22305f1176619b807d0bb23f84767869913ce0b544c545d9866e01f47f086010bb21884301898119960b844e446578806225a300c337015612dc6d4807d0b5217647f080ab1c3a05a417089e7080a1acc3c88335062e25ba2eccfe105c2275219bc07d066e0bcc5264337866e01f42ec86570c021a9c48290308d4f18f469c46578cae176447d865700fa0cdc2ec860112451a66202835b0abe3da232bc07d066e17643008a2f1996195c17689468caf0fc4055460185e618843018a2f199628322ecca1b05e601f2238cf0513090cde03e8337122d0da64c182aa866f0bcc5288a4d205628ba154c19112710a8625b8d42827f16b4771407d8c2e02ac25b8fdd00fa0aa411482a11f7a) (q (ReplayFast.packedGroup 6 0x2eac1ee80068ceb02c4354805703fe2ef433a869517691aa601a8b3303fe1aa45de4b33802a09ac0e48b33177a14bc2958bb5067a2efa599c0350d532ecc33a8681870a2ed233ac04b0162246c1358d2e81670f64003400180022ec41978cee800302cc5da8001194e10fc00b8c86816739cc34a8bbc800339cc5de805b175207a4059800100be19d40fd8cf71d562eaa338c39306f60d045d9400b801606560838b268017053c0588ca5002e002c3548b32801719c4000843f190d00060288e65020a041c000800b174e2c9c6a280b10ea2017c5d481d1032a1aa434086871d562eac0ff81fb177a2ebc2838193044e2eb41ec8a56832b041c5938105174e02c402f81d10ea22ea40a78b33175e07ec1038bab177a095c283819505ca0c3a599c24d03730c8418841b387ce02c407ac04b00de3b0202cc0b119322ea40e889e30d0a34441038baf04ae05dc19e8bbf00b22eb40258b3280b302c464c8ba9044e0852003c0b10096001c5da833d177e09bc02c4007809602c46f38bad19322ea474f8207175e09440bb81d1035e001c0d986851a2237742bf80f519822efa07ac26f0a520f9c011809c808b246c28c8517176a32e45df4007856202c45d582b91aa62e8a002c14f008a0aec002866919fa1a1c00581b8800b001400380f49c0b019c0bd8e811ce22ea40e881d911e62c9a6fec109164d37ee5d182bd176137e61c68bbc9bef03e45d146bd887e111435e4ddb8a5e376c1bd4def809602cc04e4deb857a378e0828ba29bb30e2c2708bb89b8f019c12986689a4b15fc5504c89849609445d78d2517590d161a28de2828b05140a18ba3174a114454746bd81fa2e8a220c33d177e02c4136852b03fe376219ec441067a2eba220c2071d3d0cf664480b11d2a2ecc22080331752074c5d581ff00bd074e0e9833d0a361af467b8e6e888310fc2208dc71745110622284411bc30f6c5dd4dc781f6004c6444441887e11042228bb91bee2eea34acd451b8516ce2c08ddd0d2a1abc2d94dc3870a2eca6e0c0671d0936de0ed81d303b22ef45d4805d164d36d61de8f989b2f0ef45d94cc18b0233045db41ad8ba6145c0ed81ad00ce01945d682f7174906b61258047035a19b463f817502f61bd41128bad0b620bdc2bf8f7887570f7c02885d30a2e076c1258de7175a05ec68686830d1a089c3578ba90b6215fc1d583bd17660e4c3a88b2699f3014448d8d9719f1368e0838ba29b2f16fc64f4d8b962e196a6c3c0ff01f211440098bb9071632245934c8b82f6322c5da81d71cd9322e0bd825919322ea40e981b519e6144c1588c8b004e03e2694c91b0ba62ebc1308720867b146c19e83d306dd132621f845d1d862eec1ff83d502a61322293cd2908d9148629385209af30aac1568be9807a039a51bca3705ca264a4a3c94705da0b945054947928e0bcc4b24bc79af207325aecbc716ba041c5f44bc7822e2f1a6bcc5c7042135a623086129ac7044c0838be28c0f181c1654d43806a015a69cce031bfe09122d9c2550b650586182816094c716e45314c359a7230d40f88b629a73079c0f48b7a9a4f13ac40d4d1b81a603444004ce18b1e0bfa3eac7d502c605743e947d590ea056c3ea4cdd88123dca23ac40308ea1072669c40501a21072665c0fb0591330e2d08d5c9963169c6424c838382083a5c9c6330c952d3e28c8b928a0f2ea42838bb2967b2d3c59e4c81812a024c038806f1c492dae5b5858116f91e563988d2702351e063c0879498fb04145ac4c7b8b4a342a634cf771cad314e7298e8c988b0f9c6b44c4398fa3b1261ec5490af130ee0b484ee951b13cc708448989122a32412c82501a61ffa61bc6070c16013402884689867034c4ce49b98b7e26e2110c21d0442069a610c4b914e517562d685d4983f187c6bc4bfb889e32b25f8c61f059623ec72e80fa97b736dc76b4bd9802a346a5e4c88b005504fe2a9813e9723010c022804916892e3e6d584b3092e2e1601f8434967f101c70d44ad89f212b259bc4bb08752c2e15a8b0a966701bc13489b8957b2af423b8a9a9617095c0db4b0787b20dfa582c1c104152bb62b9864c95d302e42774adb95b622bc2ad88b895b7159c2b18afc95ab0414089811516912b3630f8dce95872ff459f838b17f52ae60118364955b2cdc5ed838b17b12aae05d83fc953f004c54f4aa1975e2ea40548bac953f009c1b24a31857228c2549c0b500bd2a462d085d88307060c13281c6951f031407d4a89806203aa0b9c0b102e52a1e0d28d35150b00f41564a83817607ec02b4009801200340d6481f950628d40ae881e9507058c0ad883089af0f5426b4a81817e03f253dc55908fb185c70385f50be6344a098c47d026129de3108de094e7167c6854a6389f21502530c3d70b76165252ec2891d0d296e30b8e0e8437087c10d80aa94af01bc132809c8357013c025800f00360a440d5820894971a443604a2b8b46358a3b5c2d30f110b8e171875c88f70b8c23d875d094911ee171875d14560b8c04c84d10f5e01343b5847b020e304a515c77b05da1e92255c2ed09551e0e3c182ed14561e0a518c2b7188928b6197820e94571f2c31982d30f2d288e06a84228ecf18e43b34a1d809e013430682ca8cc7198c3204a0f8b4a0a342f74a0d8c6e1d9a503c2ad0351247e76c8edc893718c424d44ad8b3a) (ReplayFast.packedGroup 6 0x3145d28065018e001c013866d19ee027c5d880a3018a2e9403280330136009c6a58bb50a363a8204fc4410136023c13381ad175a2ef40bd8c8b1cda2c9c04f8bb4814700cc04d808f018a2e9406380270032007c043814d0286052c5dd8ba717620fa40008d2104d62efc5938baf1756076404f8bb507162ee422884d2813f2c5c022845d177a32dc1c04033803e0064051809d038e094c5df80c90065022622e8c86806703145d281430146032c5da80271ab200cc5d58047018a2e940328007003e0064051809d013e19b437a80cb176a02245db8253177e029c0d98bb1018e009c58b8dc1175a0ec42bf85930b62184c6948461177a14b41c040cb81122edc1298bbf003e0064051809d013e00cc5d58047018a2e940328007004e146c1e980b9174e050c33686f5076215fc2db408984a62efc1e7801f0032028c04e809f00662eac02380c5174a019400380bd02b22ed409c80cb01122eea09cc253177e0f3c00f80190146027404f8033175603145d28007017a04e4349415984a62efc0198bab0a360562129c0c5018e2c5c208825319c2184a160c6851a220862129c0a30a6617342e880c503662ec4208845f176e029c00f8019013a027c5d28007017a0b0418e831f050e2ebc13f869d0cee046c1298bba8a672c5c06280c70822117c5db85130a6205645da445f8b220bfa208c0a303662ec40638027162e240c2898531176a05641f3c3b1176d0566053801f0032028c04e809f00662eac0628ba5000e02f41e58139177605640a181c781722e9a0acc0650d420ac46c34139808e0194044c14d011219e408d40a7803e028c0198bab1b6e2ebc6f781dd164d028e1f381b3176200cc06281c7014e2c9c05280a3175e2e9c1978cef0cea2ee2053cba507ae2edc1ed8bbb09520f645df8001174e04e40538baf02b239cc2a1415980022e9c5d583d9176a146c0ac882a87cf03145d283e7029a37821f3c3d7018a2e940328007079200cc5d58047011219e405e8bb7023637821b5c14b000e009c0bd8dc11a1a0f2c3428bb71a220ec42bf821884a7117c2694193832616346b4424d88ba064a0e3c019003e027c68b41b3818a0c3417d40c9818a009c1ea83d317762ed40658c86806714e40638025162e073c0198bb5009314d429e86128067031c01281cf038e03145d28007162e10440248033164d01265df83d300920dac0e88065000215ac0ff8ba7175e2ef40a1832b014e19b432e81b280672c5c07f86350c2614946fc4007804a2c5c123868107ce2efc01981cf000e2e8c063841081672e9c0818b2680670f9c5df8253176a032434080bd003e2c5c15880330a2614cc2e084111116031c5d184d3177632ec5db859101662eb2019c681048e00940e48033175e09342e743e7849e2ebc3408247004a1aa412d8bb107ce1a02003c107000d094e34086950b9e03243408027162e096c1298bbf175a14ec2c7888b03251a563408247003e00946f48bbf049e1c845d740c98d02091c01280c9177e093c5d786950d53071c019c1fd00662ef234ac68101922efc12d85cf97620f9e15e8ba31bd6041c1f340c987ba032229cc0c5057a0bea064c2470d022c5c06485cf082314cc29c40c9804e1a0412380bd018e03242088ba307622e945db85cf0a2614ec5da87950d27134c5dd468180322eac128c259177e0f7464440b3816609445d5458d87c616341d840b79a3e02dc005450784ba141a33fc2631a2d19d600085e5822e2c9a2b5c20703f6150a0bacbad02ea085e12a8216800f001c593452987a22ed41ea83cd177e2edc1a485288a0f08cc6bd44c98bca0ffa220c0a7014a0f9e5d38001164d06ce12781b287572ecc6498bb4832b2e8c02c8194871f06545d1427b822a2e9a124c4b3087507a61e983d5079e2ed45dd8bfb176d06ce2e9827e808b014448d809d1bce091c1358261175a2eac5d7817b008a06d4052868d0d5e353c2c083ab176d015e02b8b2683270f9c1c04033923602cc5d682470a961c845da803302f30e34593403383f600cc0c140b3849209545d78bbf01760f7468f4059800e2e8a019c1fb19ca2ef454180331752141c15781e910ae1dbc17688ae805b079c5d4400b82262e9a003c001020a2e9a000cd45176600041c78bb4800300040e88007177a02c40f488f317510006000800b1a6e2eba005c0b1000e2ef448d8001001600b45df86751762174c1ec8e9f064200040fb8ba90cea2ec412680b10096295c5d6822702f209ec3498ec6805b09b4622400b97463a7c0008675176207ec5d782b7001500060038bbd01622eac74f81d100b202cc5dc8d4508822ed40d98ca70ea22eb400b802d1752141c0bd8d6f1f52144c22a8d0d17461a1433f8193044e2ebc15c8000888335145d9838f800e0e145de40b3800e2ef46a2838f176501666a28007177a2ecc02c838f177101665df80591766001c5de8bab0a2e3a7c0e880b11a0e2ea42838e6f070a1a345da871107b213b42b583fb0c7a3a2202ccbb3000e2ef42e8838f177213b46488680800f02cc5da800700b22ec2059c0b101662eac0ff8ddb002e015a059c0b101662efc294833d802e3292059ce9f01662ec41038baf056a0cf40058ba2867b02c464c8ba91d3e07440598bb113c60f6434486f31aae329400b84c880b311045d580591d3d001e19e8bbf0cea))) (q (q (ReplayFast.packedGroup 6 0x2240168d1d00b20004593805d1756002c18f809b013202540008b27065e2ec40ee8257056a2c2c34486ab1a5a2eec0a9831080bb029c32c804700b2022469c8047177a14ac5df80a7044a016404483c90136026404a8d2d07ae2eec02e8bb6814f011c02c8089013634645de402d808e01645da808901362ef40008b27014e00b414c85e91b52079c0d28ba8805b00045938d8b047600b2053cbb5008e016404483c90136026404a8bbd00de17b469683d7177e0a645dd8bb7044a17b402e8bab014e2ea42838bad0b021c7a02ec33f00022c9c02e836f0d6e1aec68886ab017a02dc6d140bd997e060c0ba40b78286031c15e825b17610176222805c814f089473781770d0a34442be82171a1608d45d640898136026404a8bbd03a2080c0fe8ba9175601bc5df8e6f0d1a1afc69683d717762edc3988df500bb02f45d14059808e01645d5805d176a146c041c06f177d01760238bbd0a2617b41ec8b0707fe38b42ba40598a26011c5de81fd1a55011e0008b271236011c02c8bab009e02dc1ec8bb50a2a051202cc0471236145c28c8bbf176a098c6324047808e000459380510145011e0008b2703e201645df891b0a96000404180471756150c02e8d23013a2eb4053826100ce34345d8868700022c9c1c9839517662ee469881e91be62eea023c089008e2ed2044c25f12361c82042c1850391020e0008b2700ba028c0008671164d017648d8001164e026c1c687211769016648d8088808f05e4000ca9300b22ef448d8001174e012c0e8805d175e08040fd8ba91756011c042808301122efc28b8e6f0d121aac0a581590e41052e0e8805d175e08045d481fb175601645de891b0096011c0448bbf0a2e39bc34486ab010602140008ba7029637bc0acc26117620ad4191830e82972ed40e8805d175e08045d481fb175601645de891b009602245df85171cde1a3435f800707ae0f6c5db8bbb1bea1cc421f809e808f01745d781fb1756012c128891b00ba2ebc0258047028b02245df404780b22ef448d805d175e05146f783c903f62eac0238201175207440008ba70a2e39bc343814b0cd205246f0414b977a2eac28b85ab00d21f0c5db83df0a85051602e8baf03f62eac0e88059177a00045d3824704c6098412e8bbf17622eb428b81471b8207a40a5405d816a1d4402c8bbd02b22efc2e9891b009602d402e83d9013a091c220827103a200045d38ba903262eac52b826b037e0cc45d6823f06560514033822704fa1dc463f85af11dd064e02c8bbd0ba6091c2208001174e145c0bb81b50d061a1c113869f175a1cec1338bb082b3016448d804b016a01741ec809d04e209b4335820a80bb2ed402c8bbd1a66370a02cc0590a96056421f805d00de2ea45df8193177211547398a931a662ed45d781ff1766074c5d54193800209ea0a2c001174e05245dd81450295056600380fa829704545dc414382a2054c6fd413987160e441d540f599262eca037c139177a01bc064c0b9016a002c593406f975e17841ee80c91772050c0a5809d00de2eb407a8bab0a5617320a5c04b009a37f207ac1d71772050c2f083dd029603d41958675174d052e68685130b9903d60eb824b088203d20a1c441048e09bc134826d17622eb45d582b50642075c67980f58d0e1a7c13c8227175201742f240c98bc20f741ff83fd175e110427084ed17762e9c29481490656050c5d5804703ae03d4289814b019209bc1348bb1175a0ad43a78dc681931724064809c8297012c026838e82872ebc220804f04da14ac7308a5703f217240e88d2481eb11047028113175a03d45934139977a17841ee80bb1ce62c9c08dc3ff022e2ee4276800a81970ff425a83fe8193388c24e8574818f0ac42f681fd057a3bcc5d8831f062102f60038d5a814f2c9c0518b2708822ebc12f8bab03c2098c5df851704ba2eb468686890d5609845d88da3000e03ec07c845d05620c4c5dd40a3871a2ed204fc0fb1745022605d867e801b146c6db80099b0a00241b74007801a2c9c0008ba7000e378a02bcbb11bce2eb2019c2b9175500366d18007800e02f40138b17018a031c5d280650066028c0068bbf04c609b45d78bab0882011c02b8089176a09345dd8193176e046c1e68666811300cc0068bbf04c62ebc1368bab03ae09bc5d88269175a35ac019800d177e09b45d58047018a2e941348bad02f6098c5d784410146026c0328007004e1a143438d110cd208641e5857f07cd015e019800d177e09b45d58269175a098c5d7844104de2ec404d80c5174a031c58b85130a6214845da8bbd03b60daa006c033001a2ebc130825d04be2ec45d68bab00ae1a140448513056a399a044c0570d0a00cc0068baf04be2eac1308bb104ba2eb40448bb5056a1cd2044c033013634f202bc033001a2ebc12e8bad04be2eac0bd809b000e009c68882190afe16041f3400d818a00cc0068bab04d6099417e400d8066023c009800d03a2076402b400d8882028c019809b018a2e940328007004e02245dd83d5001a2c9c04f8bb51ab211046e08bad04ce3a845d8409f8882146c740866b175100360518047018a2e9403280070cd21ae43368cf7013e2ed428d8e6d0d420034158836f087e03fa04fc0330136031c0138b170e86355c5de8455072a2ee2044c027013e0f4c0448bb4813f011c22080a30066) (ReplayFast.packedGroup 6 0x12e42178a6f0abe019c1848073855a259a033c6151e42062417682af12cd000e7c1842f00ce000c0a38ad280cf12cc03383b506b22b92033c6150d9e1ccc18482ad1321000e30a8f83097212cc32c846f02c2048c2a585650aaa15a4001855f0bfe053c51f8aff15ee22c46d782910b7a227c1d6815d1a4e02bc5e24003824615542b28615029601cc1db86cb0d9e1c4c37e87330b06161c26f830b09ae0954033815702be000a039c06300ea01cc0928cd90e6636b40ab81210e3212bc2c184c304aa16d435787b90cdd04960318129024a137c25786f9098a130c38a85830b0e0954001c5b50e361abc688866f00060852091c61502460edc0a785f70c82334439f81290cf9053e0a78cd90242287a0a7c129024a137c37b8c748247185436686cb0d9e1b5437386fd0e66190426f81230bee31d20a2c1451071052e2af83591c95051625c8821096620c4416839f08de052c0a2883a829712e4410882d073e20d40a3c55f06b213d4725414589323ec441441398aa604e20a1c1df186904e62ad88a8825b15442ab88ac82133ac4084855f0aaa2bca084ceb102122bf208dcc3503ba07545b441099d620a82081c0250026069a080c5a1043a091207ac351075d03c625c8f8e81df168c63b40c5862a3cac06282c881930d8474840c7950a0aaa05ec2ab1b62068c07b802a816717dc2f98da0815313ec1ba853e814f0aac1568333058e00f470040a3804e005c072409f81a2034c3fc408989822b12043c08717d6041c5af4087822604145a5408389f215d2037c61d0c661dbc66f8f4905920ccc30488c7151d017658c8b1b025901662d285a707f9015e05d8c9c808f2b545ae404585120ce2019c30313c100b60d1800d81c60aba005c1010216045c596400984de0272003c5c50b9a0f8c2cc40058b3e360a000c0c9001a00245da8051005a002c5d5824b00022c9c0ec844107b20014037891b013a09a45d680071b82144c1c980f4800f00140048bb500a20f6448d809d04de00ca002c009176a0f640288001164e00b40058bab03b2001c0198de7175a00143638687008e33ca002c009176a0f6402b851306f60cec5838005176e2efc02880070066379c5d68581008a2ef40068b1707420ecc1fe8d490bce01645dd8149192e2e9a02cc45d09ca312202bc005176e2efc0048bb507b2014400380331bce2eb42c0800b175605ec016824b00022c9c0ec82c11a19001e0028bb700d200245da83d9001a0144016800b1756092c0008b2703b2110402c8dc1000e015a02cc02d00162eac1258441000a2edc0348001164e010c006866f0d922efc332869b00122ed41ec81d90a260dec583813906762ee422a8ba3020601645d34007801a00b40058bab0496000459381d90882001c35082b1057637da022c005176e2efc0048bb507b20034016800b1756092c0008b2703b2110402185d30a2e01144fb803397620f640a78153028e2e8c5dd8ba708ba1394268400580122ed414f851300662ec40048bb5195a0034016844100162eac125843f000a2e8c22a8bb900021792019c009176a0d241ec800d00a20004593802d00162eac2208de7175a321c14f8513017a38145d98391177211545fd8ba302a22eea006c001164e0034084800d17460f240048bb500a2000459381e9177e00cc5dd83cd176e33fc14f81030b7e34ec5d3403383d22efc0068ba300122ed4000844f016633e46f8400d80122ed40008b27000e03ec22a845d17722eec1ea8bbf072a01ba004c007001a021c004400d800e00341588df7001a002c01940478562001c0778df6801b011c0008b27005a002c5d5824b03b200341c6806f177e0e1c5d981b70d1a1abc02e868b176e0f5c6da80890afe35b202ec007087e03c404f4047800e00260ca8d5b0011003628d805c801300241e583d1176e011c5dd4009805a002c5d5824b00022c9c0ec84410012003402ec5190105011e1ed8001164e0e1c6ec8d9707f5002e0058265175a09b45df802d088200045938047177a07bc2e9805d175209f42bf8581176e36d4051405d808e01745de40a387262eca02ec17d00022c9c0058093009e001c1c98bb3008200ac1a080a2808f002c1328bad04d62ec41368bbf005a2c5c0238bb50a5e33a46b8829f069a2edc2c0805d03f224dc0e5405d975a11040008b271752079419080a8808f029c02383a9176d011e005826b176209945d6826d177e00b422082710b02011c0e881f906422a82023c00b04ca2eb41368bbf0b02029c1e9826b1762026c016844104e2011c0638ba9154216cc19285d100b9031e0be8041140d029e00080a7164d02f604484ad1b69011e00081eb164d002e027802d00022c9c67f8bb7008e2ed40f5800a808f013c1ec80468017013c0058bbb07b6011e48d809c801700b40008b27000e0e341c5806f17722efc023824f067e0f2c034844100022c9c02180070cd219b435c86ad00161cc41b78ba30d7a0af415881b91761002e127844100d2000459380430cde1b24332869b0016016612784ed19de0c7c13f85d10b5a0fe41d983a0808f050c0a88df6805b2ebc0168047177a000459385ed07b2046a016c047177a00045938bb5005a17b402c800a816f0ff40658ca0814f0e1c5d94089877a0ff202ecba700b30004593838b07fe13b45dc402d976a01640238bbd0136)) (q (ReplayFast.packedGroup 6 0x8ec0d344079b9202aa1f9c5a31b510f9e1f3865a831707440c543e9801e006c0d443e7809e013430343e5865e011a1f1c2f50f250e561ca81dd1cf10ef609a8d9483fb1d7425f878308f63cd40fe8c188563187471683bd01de0ac21efc16d009e012c007801b03da309c08d42b185ba1d8c23f875f0562308c026801d001e0d943b48359079e301a1eac61d01de1e141de816d00960074007801b0f160d940d3835918f636542748b8887673af41d9878c876305b4027804b05120ec21e9c3871d060f3a1e8c051009a1ec43d9836d0b5a303a1e7c4ed071507261ad84f303910f366cf816c877b05b4046804f052215cc21e43b782d203921dac6510e950ec60ce820883fb0144027804d03fa36ca0b6c3b50f320ef41d883b7076a1e640468051009e013402581fd143a085c50682ad05e61e943df836d094603840b6875502b62d640838be48797186479143b1876e0ed43cc804f009a0ec40fe8a1d042e28341798051009a012c3d287bf08fe0db45c6810718150ef617982d90f250ede1da83b709561dfa1dbc2e50f310ed660683b087430144027804d07410ec61d8879687670db43c58051009a012c00e800f06ce1e1c1ad8b87020e30121d8c2d90f310ebe24e8bf708f50eb63c58e570f1d0eae00c800f0bb2039a1d0ca3117fd0e66027804d00962dbc15c8b40872f3034506857a872b012c73c81d50723075c5b2438f80a20134025838d96720e1c5f2438b809a012c1c0cd63168604145ab43798b4a36a21bac2b7056a2fe2166c2cd188d0dbe2798f250a190dae252804686c313cc2a6850886a31fa418488cc869f189c3148788869b0d342ab856315e90d36457855111690cfe0138019055a3424155432b9f9e2642192c0b1067107de56d855f1d5a15a4456406983ee340a031c06300d22f0a18fce7f05bd0c4e57c8acf152a3e9c53542f18c2e186454b42df926e2f2216bc2d713de218c17889b285af0b7c45782d714790b7e16f82db10ed0c461a78a76861f26541728a3a85fb22445cf426984d232aa166c2b91805061e0c3885f031a063c46842bd857a0562160c2ed11a10aee47082d3119d0a8605d83fe84ff0d747928e2a84fb11cc6638a4b072d09ee2a884f31d7109e6248848b12d507c62af81f08023004455c426f9a36209c067897484db157c43b426987ca39fa133c06509520f342634197832e067c01542658c7233d46d8425b991a096a131c40901d9096e2048c9501d9096641280d1019e25ca12bc48d1245095612a887d05d2255a12ac2ef05ca216a129ca9f0875094630f8a2a849f02e46a041e182860782096c5530259000e25d8002849b187c66e42478b3a29820e9c4b303a505e605d8178815318d405442458c7a0fca11fc12f1b99089e2048b8e8047008c501421984b21a2a0c3c2a3030d004e00986e4842f188472d4215892a140a105c55f1e3907fe01e8cd483fb183c16541cd84d607320fdc35d090a2f6a0f8c6150e96334435a85f51ca907be38286151caa17e432f41e99192319a0f2c5a5183d078665880aa8363158c316836d09e606c428f41df8c4a153c66841db9d720d6480e41d98c3236820e9c49d086d07260d98ee0838f37546d241b9896e30ea0dbc3050e9506d636f844a83673c0c28441ad8c5e333a0cac30b0e95064e57483fc830b056463582f882f72c2458885ad161d05e61ee84c882ef1244245847f14f905d625c843482a310c40a8415f88d202fc166406f862a01bc795408585920b2c135808482b309ac0e74157893a19320a1c59f1909046e0a1811a82a711e42608746829f18646dd4145828a053c4424151807e3c241b340259aee0de200ac015004a039a0a7c3571105052e06e80d7131d05161ad8882824b15c43b74037827a00dc09d41238e9617e4284412181863c3a07ac5a11a1501ce53b8924800712e4001807301ea0484091839f15c2126455841238972000c0a284b308de04940a58123075a2bc40ae83f91b3e3a9c5498b5a82972bc40ae8f8302e2294c0b083ad1645049607a81451f0610bc259846f09322ad40ae82ad024a25fa094c2ad05a625fa090ca790932297a07ac145085e12e4259843f099a03d45328a69098229a40ae82ad12ce033c0918bca81eb01cc21f81451f06109421784b9096611bc30f8121094a03d409441479e6a0fe2094cacb02ba0ab44c581258c360c2466c4123997a349a07ac43f073e101c09184c115ce13dc1b6862b024a12c408c80f513d203cc22586e10e2a3fd42c340f58c663cac7b6881f02e203d46148d7706f90496315836d09ee1bac36186e30e02112c09f80f315de27a479e88a700aa155c1cc4123880e2cfc37586e90dc61be42238ae702ba1372090c073028a12e4259843f08de129409087ad15ca0d641da84f50c5e1b3435a8ebb1d7104860ae812115a613d41ac8ebd114201542b1839b11921422090c39f09821362039c003028a10b425c84b308de2bac53a8add161e12642668ac102ba130420384dd0df21bec37486e319f6112408c89fb1e562bec0b883591849000e0a284b90966000c5758a7515ba057403386f90e0a1ba417089fb00e62b0472e84f11caa2bea039c2e113f633ec17981191e562932033c46f09bd000e00184b900ce10bc176807280cf0e7c21780668007000c0a2406785da0ab44c540038006) (ReplayFast.packedGroup 6 0xe2e0078dec82cf003c0b34369801e34221a7c00f1ac10a1e0078286813b003c04e402b801e00aa19bc00f18dd0b8e0078c7085a32a3c16442b5891a0632159cfed0cc50ac66508143045107f624f8cde83f718846e441938ab20d740c9818c83570d740fd81938bea17dc7148508831b3d6c76b416d8c4203ba075c4bd14e5026666f900b0559025e09a8338811b184c028c00f0a6d013e0078368809b137c3968c6c80971b241d1401d801e037446f401b96ae04340828b31140a2d0a00cc8e901f5003e00d82ab003a014400c800f009e012c24e84e301d62cba025c01d02da01340258019001e002c1db8046809f0074046800f003205b402781b901ca0e52027c0510c66006c027804b0c86083460c408d803a014400c800f199e12740758b2f09da007600e801b0555007604b80508037014400d801d1c5a1ea200ec01d0032003c1cc82ad01ce014404c808d07fe1ac44ac401d8036063400e80511c5a025e04c808d03fa0ffa00ec76b0ef5006e04b805100360234026804b0326011c00580e102de12cc6d4864d199e183c07683550a9618bc3118c0d0312007400783650f7a30843b981ab0e061c343e087c9027e1f1a0d5c3ad0a2203cc1e887b48327006c028849d0731025e00d843f02da014400c800f08f60ebc66782b30c1e05a40728eb48037006c21f82d08037014460682b5012e064c00d82b10eb601541ea401b812e01440c9861d01320234007801b016e069a0c9c05102da191c6678203023713b419c409780a20b8c606843f02da026404b808d0032003c31782ad01ce0eac08d84b702d208ec21283cd035617340c983b307fa0ae41b5822907a10b8e21f804d00960064007847b01d62cbc276800a85a30b8c028413f89ee04fa15ac05108de36e423f87a8856705b4028864d19be0acc6768c18856705b402882ad0672080c212865909660eaa0d4cb4d02262fb20c9c04f009a064c089810717b9064e027804d00962cec0828b50819731f45a2405180a20acc0b68da50352187c25d865b0f96064c06582890522026404683fd0b3e3f4418a8229144d0ace0c9809902da032c14882a08353064c0b680cb0522026415080510f9605b40b4804d0096011c2518767189e0e2c1708e7a80a3032c0b681a900a2064c1488099009a012c00c800f055a039c1598047092e0a82159c0510032003c0d482ad01ce02340b784970966098c7418da88353003c00c80e50352003c00c80e505da064c0b6804f009a0b8459783b10eed0146159804d009e05b40c9800f003201440728b2f065e0b1419b42b3801e006402880e503531dfc0c9816d009e0134597832f058a3eda028c2ad00a206360b6804f009a0c54162418b820e04145b0405180a20b843c48481032605b406582910f220d3c13885651e0236fc39e40518032003c07380cb02da064c1448051009e01343ba87550f4a1e4c18580f3031a11fc2598da903520cbc0c582b3056a2fd41e98bf28567062c02683a107a630020c5c04f009a012c0c58b3a835305b431680f30326032c1488099011a0144027804d0096011c21883cf071e0ff4270811306d6021c59d8b45162a2c4c3e287b708860acc39740cb81961db40d482d087630cbc16241a98352064c0b6804f009a012c3b382c5094a0f920d4c0cb0eda064c0b6804f009a012c0d482e10eb60aac3b382c5065e011c21284b309450e5e2f985fb0cc506ae3cf87908353032c0d4419382da064c0d58d0f0732129a0d5c19303560234276816e83570ce40b641938326032c0d581a983521db20d5c397032605b404c808d1a1e11ec1ff8959186e32c40d54397832601340258019001e03940054395809a012c005419382da01340258397067213b40c9811b0015064e1cb816d072a0ce427684e50c42325c7eb84eb1a8e0ec4687809900363a0c0c9843506d631cc7bc4397872e0e663be8ce312b10e5e3d783951fae152c0b68099011a0e5c3db87a107fe120c6cf8e5102aa3a321cbcfd70f5e152c0b68099011a0ffc6cf856f02aa123c26f86fb0daa1be43488e5f0c821ec43ce85f71ec10e560b680cb0eda0e543d7877d12b2123c67183390ec21d940aa840509be1be43488f610ed10e56065876d072a05b43108c61192e0ce21cac16d0c4201440258339192e13b4741849512010dae2cf84b51b510b46170875a83530bb43ab418d811a0134025847b01c205bc1b5411b82da00640078d0f01cd032e17a811b02da063419c815501961ebc4ac84b90f561e84202848309be1be43488f610f6d06360e8818d0bda0f7a0c6c0cb013202341ff418b856a0e6208dc1d1009e012c08d81ed072a10b42be411b83a2013c025800f0036062c6d485470822046a0c5c2f503a2013c025877f07d20b4408d87930a8e0f9a065c16d03a2013c026804b0316032c0d483e3058a0cbc1cb81ec8197062c04c808d0195062e17a818d0eaa05b40c584b3096a1eac3d0879b08761dd42758d9488770d5c30c86511c91062e0b682f503a2007400787b7085a0f7c1ca8547051a2b346d4865b0f420d9c0c58b24831b05b417a81d1003a003c00d84b702d20ce40d48d950eea1edc0d383df031a151c566865b0f420d9c59241a983a2013c025800f003615f408d842503510f8e16e83e2885b003c00d83e906f2069a212c16d001e006c6d483390823))))) (q (q (q (ReplayFast.packedGroup 6 0x10a430944858c321ccc384835b0a1217fc70444818a9a111e279827e84fb0d5c1b6827c887f02cc66841238e6e1b5438281228877243c232418f8612063c3e941cf84be073a1a6c62103850ac63068498835712140d5420b897a0ac2032c20b0699018e032806285e3185417841238c2e048a0a9c65102a502ce2f880b280e7188403943b18c9e296a16dc481157904fe315813e85532a04156422d9b3a063431e891b055a10fc11580ab01c2111a115cd9d055a0aac6e68cc4831b08b46ce80ab1b3a0634154854f045508b624a8d9d031a188448d854f045a0aac0d08cc5023a10ea159c9070606284a11cc555055508b61548d9d0a06063448d83b105aa0aac0c484c90caa17dc3148f6b045908ae16d82e110060c2c469418d892a0aa42b08d9d05aa063411c822b045214b47e18a131442100c159452d8606236a11ccfd10457367415482d50a0613242b082db1f8608aa0c6c2a90ac2367416a8545031a01f429685691f86190439b86910dd228245098239019a0abc66281191f4e28a22b4cd9d055215842a2818d060601f446d452d94720aa418188f8831b0aa42b082d50a06132429685691f860634473830b102515a618183050fc23aa480087de8ac318dc0e084ae8a8b3f446ce82a90a5a13241548d9d0a060b542a28fc306b231a22a2c2a91b3a0b6e181830505b61f6a296c52d10220c2c472452d86060c143ee45038a0623c418588188a070c0c18287e688ab0d6c1ac89bd01e62952154cd9d055100b6310802d202d0aa62b082a908aa14b2271c35b13790ec631084091b56089c06d83b085530aa431b81c1059612ac2a782a98a060aa427182d50a89140e2b085028a9f18dc0e082cb0c4203dc48a854e8ac318dc0e082cb12360aac25585558c6e0704165862101ee24541ca4503892a140c15582ad198a038406d811e8a8b1254668450385aa0b8428185448a9f246c0274547923610fa27ec24d09f713ec27e84ea8a8b33442fb862905560ab40c480cd14f607644e6440d881a102c0274541907a0c1c180883e8a7b0a2410844759b3a02aa11cca2108ea284a01cc039015b08e405640fd81fa2a042068eb48a7729ac4198e49125114e60ae84de84370be410d809c89c32f1c10744c98992138440a42d785ae1f4c18187cc8a6f14dc3f28303102d14de182830b11dd0ede1db82aa8a670a44108820f0b8e09ac19945318556066423d452d85c21a9a295c31d0a530aac6c882f88a370aac156810317d10b8e7f382e28a07193c4fd42d58aaa157c16a801305c227aa131cdab0146098a22acd9f05560ab411f8cc487a3169c67142d585aa11521d6c61f07a10b5616a83ac89ef0bcc49844eb88a20ab21d6c3ad0abe140a270c30b11d90eb61d684e1130e13da270c0ab075b246c2a583ad09ee0a446cf816b0a0e0fa61f7809c875b246c2a584f71b3e32f41d683e886a303a400042e786a213ac18587fc85af0c2c182883e85ab157c27080130c7a0b9c16b82d485cf004c28d89b305ce367449f42d79b3a0b5a16ac2d51e6d146e009856910c5140e00982e10a05141e04781bf0879140e17989b289ef0bd417080130abe218a27ac56101cd00e601c803d028113ae151830706a113961448d0e89c7193c586434f866a0d3c27744678c72119a270cd951236152c26eca0f049e3b4a26ccdff066513461fa83ed0139132618183050fc51206246848114fd04ae185812a898f02ac27f82de88930bd422442c58052005c0d3426d951e0b12009c0130abe09b2262c2ed133d12fe204846c84db155457b401388aa09b400984c7097e115431b826d00261314263c91b0a96283c1d68d94897f12fc31b891b0a96188415580c702062a1c1d982cb0a82151422f8530898b12fc261c2ab150e12ba25fc55f05d512c630f83371bbd0bae45882eb1331008e00b80228033006416444af859612ae07d80bf05591146071845088e712cc30884fb08e60d9407642d185a20bea136c01305e609b224cc6110a6a11b223dc01d0559098e113826288e72e1421b426d8ad209b2234c6590bdd098e1b2826288bf184422d854480271154234801308bd11a62a58291160a320c230cd071b3d117e2af8f0688ab157c22a445d9af2005407b800e88ab159457f445181b600aa227c28f066111261798876888f128c0e34013855606846ce86211236152c31b81c10596004c02783b31aee1512221c64f15f5110647d9034887f0ab41558199034236743108121087e0ec40a584f901b60ffa21fc1211ee510ee1ca842d881e0ec2212c16b08230a3c19c43ff8556068466282ad07ef030407343e99b5e168c40d43e7892e098a0e3c1691c3a071c0dc43e5896a208a1f1c5c10b8602721efc42f0559017603a805c87ab185c708425398e6047c6e6825283cb079430f84bb080d0ede1db8cc487a70a3c141809c87a310241d843cf80a2166a1e6cb9b020e30520b3c167013a02bc6c043b7823e373418fc103055d003e007831e85bf003c16f41ff801e07fa0cbc00f032d093e007824e838f003c0e340bd801e02f2090c00f02410ece007898e8763003c4f2414b801e052a039c00f00e50ebe0078cfe868b003c1a24009801e00221d6c00f13710eae00789da8747003c4894317801e0c5a1d0c00f12dd0e6600783f6872b003c4c14023801e008a1c7c00f1bcd) (q (ReplayFast.packedGroup 6 0x25f208dc0f1045a18b406580050966188408d80ed0c1e18442058ccf1a8e3eac30483471ace07b2116c0cb01e2000c11683f112fa00447a2842506320fa2116c0f100060ab400280db018e188408d80ed19be183c3088441098605f40fc840d004a08b208dc0f1019618842de811a81970014065800301e212cc6d483c10b51032e00280f10006032c076891b081a03b4205860f0c22333c2598da90a3214fc3168fab06fa0aa415680e303ee05fc2d48f1f07d617142698c5505fa178229fc57d0b52246c027451981da183c6678611055a036c0718621088205f419b80250a2e08b648084950b65032e00280cb05521464078849d09da08b426cc109031508b619c80bb00060cd41308299055208b42d7818a81f7339c26c40cb8006146400280f1055a036c2768339066a02ec130829901f607d42578b0701951466078800308e5145e2be857503f212ba239c4ed0c0903c607882aa85031884222422b82ea0fe2078c0050456094407882811b3d03c6115800504a2000c4be847301e212941f180030a2b0b142fb44738c4208ac222c5e708e503c61158ccd01e215cc79e853281e308ac0018005088a193416280f1055a038c1b28dc50c4211ce2f686650671111611580050c4203c4156842f088a196a1c9c18b07261452222c5eb076f0ce4140ccbd103508ae11580030b1a15aa001c2ab000a0a0400185a51599000e002828100063674310857702ae01946e7823b0666339c0f68347023612ac1e64347892a16d2140c28105170d1c6ca42818006066c0028d9d0aee0a040028d9d076e01ca049c64d01250a06326816f01270f8c3044073894a0f7c6854003800a188400185a51b2a373c1a340038006068c0cd80051b3a024c14085a706660ce40088a9f06ca0cdc03983410c5a164c0d6857d049e150a140c0050c42373c0cd816f000908861af8e0b08a105be22283f88127000c0d1819b000a367431082210cb2169c19c816f055a036c08d8dc501da11cc2be860f08160cdc0128cb50126172c29f416f8346066c310816f011613ec19b84350c2618bc2524221800a18846e783850007068c0cd80051b3a1884146823b05020a2c0018dcf044111161af8e0b09d5088671b84a503ee08842fa83e3892a1642110c0050c420ab401180db196a398c0b78046801712e41e34003800a0a3411d8d9d0afa18bc66780031a1500161558607044200142cb8d9e800b0aac11081a10016001215cc3f9084a0ff210ccb8d16922e745cc8b95088a0ae410c436796ee042c59d403f822e041c5fa400b86ce009c28c40058442145c005800506720dac21283fd07ae0f742768c9f07c62c1c2b48673007d0f8e1f182aa8a33039c15643e38442002c48d8ebd042a128c2b4851706d610941b183fd07c60f6c1eb83d9007f074448081f9007e173c5c68b49172a2e745cc85cd088a086228bc005070b14b419c4005800a0aaa0bcccad1f52166a002c2210522080c1c284a3042a001408485c2800b088448d820303ea0a0c1478291001600141b58666800b0fe40bc83af00090e1611082030c9a3bb427683848a2b145c5b9851516f90e4e0c58113020e2f9428c8bdc870b08841018eed055a0684073800b1d7a0dac013837d06c615a4065c3930316006c1c280ca8727358c1c9818a879f0ff41ee83af012a0f3a333c3fd0e420f742a146639be2166a2cbc00b09c7167433342218556002c156803d01ce030411082fe800f001c2cb446189c6270205ccd05055d002e155800b0172118468140b98cc619b400586691e8a0a44107826b017205bc1f7809d003e35e2334c6690a3519b600586630c4219ae2f386648cd3002c2d286630ccf1884332cc97068d198e0058d9f1b2a146a26ece1309b916f62f58e8a8a2f145c5a742fd8b7a2d3417e82b913ad17865bd8b7916e62df459d85e10a2a2aea32ec03d1a29195632a81d703ba2e0a32acb7703d630fa01fc03f16ed06a63a882aa8317062c0d4464f92220d9a316c73919d60cca314cd070c4f30b40828c148c132c1c4804017804e005c07345f5973614b407f88891859170e2b483cc807f312c1c38c4c80633a2c1d085a88017170c2fa800b055e357c2518215002e00fc01885f68017002c303cd071c19002e2e18569042a128c2fa800b007a039c01383670bef321c48045f5855617d40ce83fe895f18dc25745f58b8615f2012cd77196a00922e1c5c30c9a0aac156803d1dda039c06084ed1d5e0ce22f8c1eb03ce077461845e58b62046a2e1c2ab0bca18bc2e18ccf0236127a2e1c5c30bca146c11d862f199e127c3108e8a8bcb170c2bb45e196d62dd22e9c20f02b20cca2e7c10718ae302a2e6c10b05722dda2e4cb3d020a0ae45a845c7807e010415745c39b3a0ffa2decb9716fe16045d045b79a8a0ce21c1cc55070516d623f889a8b6711fc3d342e38c22183c17145b1817634fa2d7cb110ab62c02006c751001a32922c9c43105591646248847f1565013e25c840d02ea10dc1af80db009d163e6478d03055d163604d8091197a38c224cc62112360ab427d84988113022457745878e1a1b4a2c1c35b1e4a39622b5c2a11dfe0ce2044c08915bd15a615582ad007a328a2a2c53505950ede15682ab1b9a15141db454f81220dfa2a2c23705fd14b665e8efe8a071dbc31980c70556069c0fc84ae8933) (ReplayFast.packedGroup 6 0xc1bb828680c7018c03b40b78c4202dc01e8199007e148c29a820e816f0844297820880ef01dc05b808300060ab407a83ed099d024e04982a0816f01dc48d80b7021215d425388670b8502de0018077055a0aac01e80150c6a04840af4077810612e41f981d10432382c15582ad000613f414f84b907e6188407180db00ee0dec735819b0b1901de25c835f058a0dc46be8077016d08660e8808300061024310891b009e164c2298e8901b60aac6bb81fe83a30ab404184b907e6074410c81f701b603e4296857b0315086625c83f30006093470584fa83a3020c25c83f30006246c02785931d12036c0e882ab03320e542ba85d305060a3c64e80f9075e12fc306894283a3246c27e80028373188427a85690a8905e61638dff066105de51682c68107020c1fc415f894e057a0a6c5750ba5020e04180030c620a04323408380060edc148828d01060aac156814d0a35059631084a708b9053631c86210812197207ac749094e1192070c63507661522041c3b7052a18840418003055a1d24070842f094d03866a4889708c9003e31c82cb02fa003c0908d77009235c205cc749055902b625b8d66814313bc05d8d6707b60ff2049c09b01220a62041cd6707f1020631a80e7024213d405f852308d901ce4808c5507120e0a029c4f9007f2474216802a807313e412640119a0e02e2001c0030022181c15740038022000c06e8d05191e104465240118006014c0088fd1093e343c6d282611c3a0e82008c003007e004468784b702d20abc01c89848023000c06e80d700e6014c01f849d06c636946878261096e38740b480110c420aac056813d0cb608ec2d480510102191c71b860f05ee08b42f2842506d20e2c1d383528103343c24e86430406343c25b865b0c2608ec162841280e7014c0018fd10945014e00181c70c4207840294071940a0f32035cb9b022630b2031c3d90ad5014e0018011007e05a40dc83db138a0ff201fc3f9002300fc001801100a6164c25140538d620ab40708362802300fc001805300c603846c78011086d018e01f83f306c5014e01f8003097612f41b1404b88d20ce41278332807f00fc31080031fa2127c2de8d0e807f00fc001804b0c42071c0b78406809700fc3108d46807f000c25d84b7093e000c25b84bd0cb200fc0b2803f02de0aac00184bb096e05dc28a403f855a000c09a8e388023102c020800d84a20d92005cdcd1ef100162cd85a880070014001800d0b1e0a3c1924003800601cc00584e31b3d002e155800b00e6000c0028199007e0044156836b044100fe039803f000a002c0cc8063041e0d54029804b09d60d7c03582a9055a10c403885af0c2a15942af8acf0ca214ea038c3cd022e042c5a6406b804e1884049834480c701cc147828303ea0664005804b007e00143108063123613ac013835f0cce18ec1a2406380e607d4031400b855600fc0398003000a18840d081990102083c04185d3055a002c06d80710141002e10780f500d6022c04a800b07f903d615680db0c42028620680510c26024e15f8332810701cc01f8081041e06640018005123610342758083074e0e9415c408389f218840248352810301cc0cc8003000a0a3c040807109d60e9c1d283fc810301cc147828303ea06640258003000a1884031891b081a13ac27f86ef09fe0d4c1b9809c80c73cac18a826c8017167c0054053833a14f2025c3e9007f0aac0bc85c700e6067400280030096164c28b891b009e02040cc84eb06820d0c19d840d0aea0aa410181f9010607442bf86210a42166c19982f706720fe4212838f0792135401f404b855605e42e38073000a000c610836506762a7c0088bd907463af423881d10afe06740fc820301ea020419c83330552024c15684331a160fe426a8425062e0f2411f82ff0b1200fe64f8b91007e0d9c10c847f02162ab45618b4716962ca40a6824b0142099a01fc0631722014c01f8117020e2ff45568c111826092c0a684a9009619ba0bcc2ab02f201cc002891b081a0b8c02780ed07f10b8e039819d08e612920bcc179055508b6656866282f300140018c2100e606840cc820312360cdc19c809301da32f42b54093893a0fe2039c2ab0006001431080731b92024c21982ac82df13746ca409380e60014001859d159a18846e4809302de0bf415685b9095a038c507817e82df0f7c32640938c421114039c00300e6024c48d804112fa040c0bf859f00a20ea2049c00500e6000c31085a10336373c0b7407387d6001411682a9000610a40fb80731236040c162809306d618b415680e302fe01440bc82e30bca18241a385b103d90b8e25982e30bca10d2049c2c5094a0f8c04982ad173613e40718c5502fe05e2039c6210b42373c03983e3079910a61f583e9800600140ab83e887d715f400285770c5e12640d643e998420fe2116c003055a08b41f480c712fa069c0bf859f0a020ea61d4859887d3001431085a10336373c11083f8845b001400180f50afa08b454384af05fa0dac2f2851885fb1294049422d818e000c00286210b42066c6e78073012613e466184b081eb0ab43108cdf0c6610bc2148caf01ea140a001c003055503c62ee8c3c81971724083811317ce2f7c2c08bee8007032c001829101e2001425986210236351c107411b9e8a09ac1cc40038006032c078811b07e2))) (q (q (ReplayFast.packedGroup 6 0x1d2400187791fa200242ba810909460854313406380960ab40048749000600443bc8e2d0aea042474d818a8093041461740098096000c0328ebd1fa20aac1568d9d15021de4004852b011e128c03140098096246c29882ad05563f4475e80650c42020c0048e9d00e60d2c1b980491d36047a039c54300d2128c1b180728013012c48d82ad1fa23af403280030b82021c3008008810f128c74d81648107019402582ad0556246c2988fd11d7a000c10284a302ca18040bc80091d3a0ff2032c04b0c42246c15582ad0a62068406b842c8023012c310891b1fa20aac15685311b3a0664055874909fe019474e816b0b3a16541a483a71cd20f840548185033a18ec2b985ef010608041c98011010d06760258fd1123614c415687491b3a02ac27f806502d616742ca83e1069201ac23240a9869215bc0548ef10a86128440d8069008d04160828c1682f3026c18e4177881e3d320b5c04b1b3a02ac48d853100ca3a741fc41658e920bec097804681f30acc70b8a2880cb012c31081e100963f44032804b0c4207840258d9d0156188400180570b7603e40b2860107f505960258fd110ce129c00182ad12360bec10d812f05261d14425415d89e614746e8850a829f1ccc0a78e090e12393a0a6ccb3160100460088ae6828b2a9453d8a98826b1944545411f9556083a056c0ad19a1046e18287ea822719444f340f98b7216fc29540f18aea04240bd85c518b9039e07380f1152d03d610881cf041903c61ab835b14d9039e1ac835b14b102b670380ac818f30ac0828c1281730c2c181881c816f05740ad8a32815b0e5c54c40a7872e10fa050c61119020cda025c2ad05560684001804b01ce03046e54097841e141c0c2404b80060ab406d804a810b04242ba818a810316b44fd407780ee044c0828b4080ef2f840838b5480d7127c25386311e6901961fc85731dd9018e3a8804680b7185c689404b823e372a018caaf03b100b6148804b1b91009e64082de804300847628ad115c6386454b402195ae385c54d401195b2130455f400f95e22b842608ac68007003c001805b00220ce2007c003055e341419c80031ae60aba001c003005a009c0078da50632343c0e38e1d055618840e180ad04760214298893709fe00c2007c02d055a018c03282ab018e003c010808b012a069c6cf813507e60fea032c3bd06f1003e0318027055a000c31c80c7055618840078db91e6a34d432e844d0595003e01380030c72018c05380c7005a3f443108d55055a0aac43384a70102003c69a865d0596117c032806b18a22e6c62d813503ba0fcc0a2400f804e000c31c80c7055a0aac3108d9f00ee06640bb82bd001d020600180270c72018c01682ad018e0aac3108081034e34d432e857903020b2c22d80f11eea36a42f18096810300b43108063055a02046cf404f89fe11d2013c02d009e343c31081c3004e021411d82aa810b188468780ad1b4a098405d8298804f00b40278d0f1b4a09840018d891c3a14c42128027081e027407c84cb06e211b41d083af0c1a0d8c4a1404f805a013c04283791b2a04d415640938556066c23d4085809e00b43108cb107f1013e016804f00c60ce4041c2ad015604d40fd4081826a351a031c02d0c42015e0f083f8809f00b400182ab009e015c1488295055a037432780631882129c31080731a9212f46b340638bda015e48d82ab009e024c01682ad01ba035c00186210a62080c2168c4110ce129c08487490799013e7e8802d809e00b418a8332805b000c027863900ae018c1978081014e0f9c1f2802c80c7013c02b80030c42018c040c639018e0ab415586211af213d42b4801f059607d46ff82b10a36132c1d5406389660f9c6ba8062809f015c310804f01020ce404185a5192d020e02b8621009e03bc1558083000625f41f3851a8107015c040833902d61884027811b0cd610f2040c057009e246c1f78286809f015c0018e2d0556013c1f2819d0c5a15f40fb8081067207b405c808506c6020a040c0570556013c0d18621046608ec6e782ad1efe039a027c2ad00ae013c19c80b912360aac00180a1007a0ce405c80031c5a0664090814d0c6a0202027c2ad1236015c001804f016e0cbc28d849709660d3a05bc04f00ae000c19a87490143146c042c49704b5013e02b891b05560214197804f0406000c71685690a8e1362042c28300ae109400183350e920274265872109da1192041c1451812041c5c54081816e149a027c0030c42125c0278063892e12cc050405780c6015c14580030c62192479a851a80af018c00180570c62191c2bb8d9d0006018c318864700ae15dc48d80030c62191c3248621055a0aac1ff8569002a0684101812109ea0ce427f8cbd1241015e00180630c62191c324862101060ab415580150346382c04080570709020e75e86490a35018e041800300c60ab406380f51b3a0214709816f04a205942bc408580c60aac07a819b1b3a000c31c80c7055a18840bc8e0b024205942b4808482cb18e40dc816484133574029417980c60aac07a819b0106169c0018639055a12e472e8221134613ec296831502f1074616f815f89fe184402884a708cd03d603180030c720c5405340779b3e15bc0e0817680c7018c03b833901060fcc1fa872a80ef03d4031828d052201dc15582c51ae103d6031891b00ee) (ReplayFast.packedGroup 6 0x2143a687330db61c241d08b1110ce008200dc0270c42006c3018d9d05560664156800b0036009c0b680a91d2e000c008856902e21284266800f018d006e15680cd1b3a009c00880030c42006c7e881431f7a08a451e892b156e2a5c18184770795006e1558199055a367400580111b3a0aac0d08189055a009c00180a905e2021406683f705fe084c043893900e631e400d8230804f1884013891b05560ab42988d9d0332068406b80330012018c71684c68067009c15581a10332367448d85311fa20044310800900ca0b7c27f803300b9019600480111b3a0aac01382ad01ae03340c48fd1000601c405580ad00ca01a2038c0271fa20aac0088d9d055a03340c4800300d216741a684a11d2e133400780e706c63162034c08705e201a403881310dba0b6c18187330e123b14580407180e60c0c038893480e70bc4018873315362a5c5338aa280c718cc32381f9206901761b180e701e1009e02e80090c72009c7168146804f002402e82ab03323674156800b0342246c310802700a203dc27f84eb1e9e084c06681890022000c043815f09fe09a403184e71b910176155805d055a06640d08d9d001601cc045800880e7246c06d833700a23db4004405d8556367415680cd03120044001807700e600446ce82ab00060ab406683b9096610bc0b883e3099a003c02e406385e2039c042806300fa1ccc588892b0d2e1c3a03bc08705e2039c042821500ee01f454b407380220aac05c8d9d03320ab400586211b9201ca05cc0110c420aac0d0891b03320cdc6ce82ad0016036c02884eb1e9e06240018dc9021203e41aa84351b3602e207cc087010a0532065c36d02b902de00485690595028604582aa812f036c81a8cd70555022e31980838ad2335c165405d80ba025c615407d8e9a1ccc36d87090a1e17fc2798421153501ce2ba807280c70bc40318a4e80e7128c0848363042a039c62d406980d2293a02ec171010a017447a407191fa24bc48584811255018e51e8063143101a651e8231148a282c2408a1880bb2074505808300b900466ce800300e600442b7818d001218dc0e08a62806718e47c2831b073202aa008c01105560ab40cc80331fa2002a019c01100120aac1568cc5018201cc01980ab015a019618d8398806700441ff401f83f20aaa008c011015201cc008816d12360aac0d08199001218f431081d10c7a000c039801102da0ab415580090026128474b801f00e228140b98626803f05b415680030c4208145028603016d004615581a1033201cc2ce8009002618f40018621003e01a40088fd10142246c1568451159a13fc0b88495094a011c6a88033040a189a023c26d05f500ce502804680230024155801f00d2004c31e8215094600442b480330c520f32019c01100120aac00f8069034201cc001820500f9004631e80090556007c0348215055a0334122818900e616740098615000618840e186410e6e1b543828691002201942858dd3006501f631e84a3055a0fdc2b482fb06360e6405b4069834206643108639004e0b2c27f80f712360e5200fc2ab03420664039859d0012004c001862103f201a400f8fd10142246c56684eb02e213fc30982c30315007e31082ab034200240cc80cb004e07e40fa80730b3a18f400f8d7900a2070c045889e803f0ab4310802709fe167400f807d1d16057a065c2ab00d207e400480130c7a0ab410a84a300e102ce034818a80e71254039407d8186119a039c009000601f403986370382063427c8bf080e7002403e8fd10026000c48d82ab055a06240cc81a101b6002c0288e5d048a190439b87050196190436a86151c0e01ca056c529037a3f7a03ec009055601f40e08f410956246c2aa407d801202cc155819903120ab406e80cd01ae000c310891b002603e403e81050e6e1a4405640f98026014416f82450c821cdc348811b015b03e4056411b8e0a142c6e985f9006717fc348841d0065041672f8af68167002405981c10ad23d02059c0030012004c15582ad0312033408285f30c4a14dc30a874b19a21b5c3128ad9153a334c41b40ad815a02cc0a241058c821cdc38280ad0197132438e8ec50a6d02e62188b0706a502de0b880468153167c671409782c6056c41740878ca22b82032c0650e95021605c88f50172046a041c0b7103901de0a78f5d15a101ce51f8ad3125a0c0c1da4033921200cc50a4065891203e2031ca4514160d7477d404b86061ca2012c31d05f1006e13b86dc802317ec20e81348013000c310804b002212dc0048dc91f1a14ac25b862105560a1404781990352351c04b400980120aac0cc8185055a012c3a4800300221de46ce8621003614ac047809b0352021471685d906fe16a410583c1077e009403b826100c5009618682230049018e012807708b217144f882d9019628e2012c073147d006e156804b0e92000c3bc86210036050c74d80770c0205e41fe401b80960ab406b82ab0342246c02885310012000c0088d9d1fa2188418682f9043e018c03285d902863a6c2c5836300360092039c32106462d4c60e83871835009632384e10c1e0a6c2a783528037012c1568e9b0e92000c3bc80471fa20aac1b180090332035c0d086210a96190c01280830646006c0394083944a28fc50d81c9148d006e15b810713e2115400d4073871a2f8a032c2ad0096)) (q (ReplayFast.packedGroup 6 0x3c01880eb0026002404380c506aa219c03940c59e56375c31c80c5043e0c542cf810d097a0024802812f078e113c1d7410d90ce129c09f4031814a14b47ce400f807207f42508e9700261334007811b1856021c553810d0061046e0aa81fd1d2e003c0438617023502fe3528ec48073029401c8649017e051a075c0eb07f100e60528013017e375c7948f47042605ec01c411b99b62bc205fc0bf01cb029418a80e48033042400c40e586660cd465e83d2817f046c30f84bb1b920fe2050c009014236ac11380bf01c9051e18a8d8d014504fe084857517ad045614183a08143125c0e380a081970644065401f803e0d6c04140f19cb2374409f40a581e23cf40528e2d0012051c3248115026a0d6c2ad811106c21c2c36286ff0da205162458144828f049407840a581e218cc79e8009028e333c092846f022204d405280e712fd029617280d3144a0d6c20180a506c1051e07886330012051c667849d0229051e00486d10012185c08f865102a63d0c512413593520b94528412b85ca28d208fc6f1145d04564ba82e5143504464cf82e5148d032e2a880ca81ef0d640f4827a81e3002443f40bf817e051a056c9a70a9a2672052c0a50e15010e1ad8042814f26ac1808a5280fb01f42ea40a58db6107a04bc14f0bf217ec714850e811713cc30b8509151a1c2c2fd8efc810717e42fd8f610ab606ca02dc05b054e076203ec723027d010e2ad87171ca63be424186c10df21c9426b839b09be176c02180a50652052467840738c2e1ccc3a587090dae01f41b0807280fb269c7868aa280e72a6c786899c809f021c00c402d8c2e32cc54682a71339006601680190c2e1ccc384802d1ba6013c1ac88fc805b185c0168a8d125d013e0c885051d72259201cc3b1161d00b630b8fa3151a267200cc35914e1004e03980030026056c016801900e611bc0e3808b0c2e0bb408a8111091a230409a87f50e9a19ec7ca812a802700b40ad8013009e0bb401c404f80e6011c00c402d91d60064039815b008e03dc016404782d23e72016c4b30c3e0c540568047066634040fa802c803301cc0018495003100e6137897500fa029a00cc2ed132200641768073002623ac4ba8f291e8e025c2c289a88033056c00c82ed0c2e20044c5807d0ca2197c37c804e80331254039815b0106187c18a8dd71e5602ac08e8fdf1c0618dc01c84f90031020e0ad82c100e6004c078898b0ca23ca40f28097133e26a439e81df0106198411741058c2e0412039c073023d03de31c82271b56039407b82cb03820282078c30701e1057e38286910836108c2ff8e3282bb3944473415b82b6000c039815b91d6050c08f40bd86b6224a00bc6390556066c15680170ad202f467382ca8187188431b85691af23d0406185250c25053618a82d0828f07047a041459c8a0e6a098ca051e81048e18c84d0823f18f443f411b8b3e307a082c74b1f12016a063c4bd078a3dea05cc0291e29021611e89808107310c72f404f9322020c29c402d855600b478382ab005a247c155802d0c7a251c0278495002602e2027c02d009e00b431e8009090d00b601682ab11d500b60168009028d01f603e8309060e1fb203ecf2f100100b603e802d0012124c17689908107123c4c8402d810a187c06381050a96246c16a8559005a020a082c2ed018e002403e899110020c2c468828906660ce418a81551d9a100426f40c78abe0bb406340f1832211f2063c00912ce02e60f885f30c8207bc39b408585da00244cc8009028a01f407880130172031c31f8084818f00244ba819312cd021612b8493018d020e004812280fb0aac475811b02860bb4041811b00260aac30a8085023e273c36a807c810b046c1558083002626644b3897f020a273a041c2ab028e0aac098814d02b60b9c042808b0326020a0adc11b055604c400982ed092a09bc0538974829b0aac0a288ea81070bb4041414785da26620a2cf470235050e18a8d8c8263125c131412394ba0b9a08fc8c306161fda03ec07d1001046e0018132820b0d640914033806604ca07cc2f512a903c6004813281cf156c0e440e39cae359458140b98172258a063c2b512d502e64c681ab12e1027e2118e8f013d02de0b484b71c9902b618a8f850146183472e40a3862a375c6648046814336ac1138409092e028c23380e4812f397c262408b891a02160428309060e1f7a042c8c106161fd2041c7f306160c2445f407d8ca6065418488d080ef3a3c511885280e7002417982f5110100ce001803280e3035c310819b003a0d14188807a80d3168410440658012188468a40638876118a02ec6ed009f0bcc499403385ea002427b4027880a195a00dc00903960aaa005c2ab033613aa004c0090036246c11c800a8043038c1d6401f8ab6121200dc00b0ac20022005c0030c42009c005801b1c5a007c25e89190a62013c0bb401f8556002400f800b003618c4041401f8016192400dc00b0036002415682ab01ae018a00dc009055a008400f801a8043002c3198096803f002c0048cdf093a028200dc00b0c66127c05b801f1725004625a8d008017009c0088621123600246ce82ab0332068400d82df00160cfc02882291601002e1558199055a3674005800912360aac0d081990c42006c16f82ad031203346ce80270022000c054805101ee0994268808705e2) (ReplayFast.packedGroup 6 0x232a013c0070c66002c7168ccf093a191c00e856d002a009c0184015802a0ab4016819b055500c60058007003a00c405286330c8e333c30e805300ef16946ca84e90cb5014e2b6854b08de014c25b8d0f0bd2342a029c35b013e1b643848d6510b21e8c42340318c66333c24e8052803b18cc00586470a96333c24e846f003a028c15680cd0556062403d8077006101ee001808680f3101420182e912ed009e1748974803b002c3198ccf0c8e001c2a5849d1c5a0074155818900a6009c04c80778db21c2477a4053800e2252014c633199e12740618646803b002c3198ccf093a11bc003807900522a44037825500a6007420286b3134a0b9443d4029801618cc6678647000e152c24e846f1c5a185c037802900a60074328835b00ee1b6436b8709036e14444278871031e3afa03cc6330c8e152c667849d08de001c0378053003a1504328848480a7014c17482ef1299014e43982e510a500a603c87cf05ca1f4a00ec02910a100661ad81b2801f0aac0b8856901660b2a005c00b1e6201ea005c00b000e006400e82ad0556066c0018083001e022c0d18189019a18cc30e802d0242005c3b780d7199e152c046846f00a5022e1778a10801f020c003801d0016006415682ab0336000c0d18189019a18cc30e81fd0242003c3b7856d199e152c00b846f01ae0234043805385de160c1ad836f1481003e00e80190016020c0fe8633001e191c30e82ab0336068c02982ad000e000c066854b193611bc043808b0b060bbc524408b8a9640ba043c2ef1435020e0038019003a0ab4155819b0346033400586330c3a020c043812100f61dbc667854b0ada11bc00b80d7011a22542c188b680f7007400c8007001601ea043c2ad0556066c319849f005a191445d4083800e007400580190ba201ee03d86330c8e0ab415581a3033604842bb80c30296085a03dc2ab03360ab4319849f005a192c061807380e20fe2021c07310f1006600c808a80530b944374019803a002c31980290c8e15b40038ed31b2a3a7c021812306c60ba4146897506b601545c081e303ae006407d8b708087229c42f8d9502aa333c323854b08de22541ad815f1d1900a6005801d044a001c037807b04aa00a42b1804305d209e2021c2e9205e0bbc4a4402984aa01ec056808705ca21443ac835b0086020c2ad8e090bfe0f52005c01d000e025c156800b005202f4319876f0c9215b401640bd812e3f4400e861d00160ab40148007004618cc2bb89270059019e1778066812f001c04b80a581421c1c44040978c6619240a6407385ca2162033c2e912a500560268015055e040c027d03519ce332a026c2ab055a037406b8d3520690076027806f0146013400e80a500e50076051800700ce18cc667849f0a3618cc30e82ab055a0b1406e801d1a6a060422b82ca80cf01bc02780a3009a01cc177804d01463f44037804f0c66333c3b7856d0a96291c6e9870b0dfe207c03340738c66333c237876f0ada152c0038073114a13cc6e987030e161c3436d8097111a0d6c7f68422812f1dbc2b688a50a9618cc32488990c560db428f81af206a036c18f40738c66333c237876f0ada152c0038073017a025c3b7856d0a96187416b8303055a180c4218847019a111c42040978c2e031404b8894818b0d6c44a40bd90de21e41ad80c51ba501ce0038fd105ae1f543198ccf08de1dbc2a589df1d190136051804f00de01cc02680a505de02f450b856309220d6c28880c58e163c9c15640bd8aba124402a80bd11fe0d6c50d40bd91ce05741ad901e809b01cc027806f000e229c05686170922013442480bd11260c0c04b404d8922058c2ad804d18a6210a056c86f10fa0d6c729855b014f1b0437c814480e701bc0278073014502961778a3480e7001c03982ef0c66015447b8a510ac609d42ed87250e4e1c14347850b03e613c40d78bf080e7229c7e880730ab622ea039c2d70922277c37c8072814701bc045c08b01430bbc174895a8117001c44080070e0d021e172827880f701ec17782e9129d01ee42a82e510e901e617782e90fe101ce40f84de809f0624155804e80b70d6c045404f800e061a00ac015005b00b44868ee9206900b650282c8803330e40f58b66802300442f8839116c500460f181d503ce2db2007c76f0aee001e48d80130012003c0038f471e7a029a003c0130012004400380a7001d001e0088009026a003c0088019000e00b40928009134a247c088895b0a9a16b419385d70e4a1c1438a80e31c8e0d541ce807b12ce0e7c08f402d801e049401640478ab6160a016c301054a002452681110ab617547208dd2800f0064008800f001216846c98da7043a0c6c0928007123e13fc08e8051032e01e408040198022003c00489048023050c007806f0012004c4d580131f0d003e01680a5001e011c0528143014a004479f86390145004602d8013014a003c004801104b212cc79580a904a500460528f290012013c074805b001e004c0848575163e2c840088018809f0294007804f0382187c05084f90c6e1102027c05b0026002408480a9009d016e03780a480731874008400f801e050c052403186b6108a007c0e5001e02aa016cf470149003e0528f4707f20294018803901d6004c0048f29001e2a9c01680d3015900b661984f3010e00b420c841700b626aa007c0a50072)))) (q (q (ReplayFast.packedGroup 6 0xbd43f780090fa100060078005000e055c71b800301d2004c000880b100e20143f7836d01a62c1c5e9855110110006009800713ba001c71b801313ea001c0078e37000600140ab80e90026005c005800106da2c1c5e9855313fd002e0038157001e000c00980171c6e0014074801b128224f4426855706da01545e9800b1669006e00382e910d900060b78005000603a400382910a660fc4017800b0002235446c88d711ba0d5c1b685b71799005e06880cf127500061f8800100ea26fc4e1836d17a615444e0401385a6003c001897f02ae003c00182d312ea0b4c00780031c6e004c1b6899e8027100c079800502ae003c001864d08de191c31182d308961b843488e3d0ff2385c77087fa801f001400380210c9a055c323862f08de188c0098009002e0b6416e87d310e221e4437800f1c7a0db420181b4802f004c004800710da0bbc4dd40138026001c00a82e51289005600389ba80270b4c16c87f11292252c4a984031c7a03cc1b681b4800b004c0108015011e005c3a8849b000e03fc00286470c5e0dfc32684ed0316009400485d90036009c01682ef10ca154c1c985df10d100b643085571369009e16c82dd10f2154c1c985df10f900960128007128a0b644ad4025800e0b4c17289ba802f004c010849b000e005407f808f0c8e1934276862f0556005c215803100be155c0c5401780260084155864d09da055c25b801700d6084200bc0130042191c155849b000e005407f808f000a18bc306864d09da098412e828508d6097c1fe8de5002e00fc0338048802f001c021806e802b001c002801300421934323862f09da12dc6cc801500da005c05d80b502ce138403980dd004a0aaa00bc4b7000a004c010864d09da191c6cc801500da027200ac13d006e02bc02c40139b4a343c1308e1d000a02ec04e4005896e001c04a809b01220f5c1ee83db07420fbc1ec80171b4a071c00984e5016e35fc08e82f7002a191c013860b0c22001432d4027874211b42518c1f0076092406f83cf0b51005600b8da50122026c04a83a10026139405b83dd05ee0fbc1eb84b70c1a00146cc4013802e001c687809b012a000c07c81c708de09c41f783a1002600b4032802703ee0d642ed87270d863a9c1cd4013802e001c0b4801507de126c71b80ff0026062a00bc01507de026c04880070042191c3178017053a01cc2ec82ab055a00f4012c0770049005e25b80210c8e18bc003864d09da055c30e801507de024404d800909c20a6c0428d0b01ea083411a804c802b024425b802f0ea21d0402f8d33002a2614010861d0c9a055c02b801680ef08dc0bf4073800e2f1c270869880e327bc16989968043008443f403b82d212dc2188427130a04ec063803a80d700bc00b40438aa2010c2ad806b059e290a037c30f0aa628da035c5510ab627ca034cccd1e6a2bb42b985330c1e01ac65287410191019e4ff808113e900360068ee480cb27f416e88b880b30f0c02c8dbc80af13b402b806b1e6a183c59b405d800e217c169886c80a7076c087827e80a325cc00382d313a5013e0a88363078a2612010c009004101360dd80248097156c2a989928087156c2a8899a807f0dd4166402b8ae605ba014c0b11a85008e43582d310b90086003805c802f050409e80c1151100560048c8f055d004e0098567025a158c5794013825a04e4459400f90c203cc438400b86fe0df4048833c800f002c00387ba801700540058621002e245431c8009000e014c0278e2d1e6201bc0338021007a004c0cd8093005601a401f81b900862684292846f088600a4177800f0ace28ea009c007001600240298017002a019c01090190c3201bc01e804f1e6218e43108103052e019469a83b31e82115c22f845b0a9603840098c8f0b56008c2458654804721dc422804b1159005e00a863900160024310800700ce000c0278e2d0c92333c80c802300860b2c22b804d002e32c406e805100e20bbc51f4071915622744428ac91145013600a863900160b2c22680430012188403782c503fd008e00580150046001c00480670006013c3248e03009a16941bc8017055604dc6ff8242809b002c004875300dd008e02980150c72002c00480071c86013a00ac00b002a008c79880530012001c027402990ee228c3eb888f0c320582011c0150c6e001c005800900a6013c0148ccf08de1dbc2a58023009a2a4415682ab00263f4480c8aa9019a1764038823703b2026436c86d30cc21b9c17f81190626176c1938a3e8053002c01182ab002a0ab431b800900e60132011c00700160024029804f002a18dc03380230052030c3514023802a002c09881c50c42008c22840158016014c00a406f8556002a033c2ad001500560048007002a013e22488af05de28f200ac0090c66005415680db009e0aaa029c003001500b60168886804f0bac01340438c722622018c0670085009e01388ae805b0ba44b2402785d2265a00ec55300f9002e00389990016001c1768b0080271944569400b800e01bc1964007803a002c0038013117a0bbc529402181b6008200ec003003a002c00982e9135500760058007002622f2005c91b0c66002c3238ccf093a38b430e8007003a15b400a8031004e00b403b80a0805b38b40038633199e1274323856d002a152c237807906b6106c36c87091c76061c28684f305d2) (q (ReplayFast.packedGroup 5 0xfc66f82d313fe0b4c151864d19be15cc014803b1da60a342d28021008a004402080b9001901162b9886c807706b43268cdf0ae600a416982a3034a00ec022801110d901162f6864c807f0b4c01e8cdf13e213cc01f83550c9a152c2848db913ba1c2c362847f18c500fe01e8ccf0c1e36e466f82d313ba27c401f89e901da010e07389d4807f00c44e480e702ea275201ec03d035a337c16989f4807b000c0d6899e806f06b406682ad006e00fc4cf40379b7200f401b80cd025100a60308029067100f601e80cd007e333c156860f035a36e41b6897503a610e44c884cd065611c423c8c5e807f0b4c01b403b839a00ea01ec0d3006e03341568db912fe00fc4c8803d10be100c4cc81b10b0e3d8201ecdb9007a25fa01fc0cd055a10540e3826e807b2bb44d480e7133100ee75b8332806f333c06682ad19be251430d8db913ba183c01d880f01aa0c244ea81d31a9a10e44f489c902260d5401b83bb024e136a01dcccf019a0ab466f89450c1e036406989d4806f13044f3403593e60db44ec403388c20d641ab89cc804f043c01340018ae60002018c55101ed00be0038fc4805b154c63140278ab6076a011cee11e0609ea010c18319d6090200bc0210046000c00b4023801226aa00dc00b05a6006a000c6470c1a38dc00080070a66091c05a806907f5006e00089910012002c00082d905ba000c43a400b8002001c4f4800f0016004e00381331401002e00389f11c6e27d4007800b128a004c4ff854d0c8e18c44ee80011dda03dc00e89c9184227ea009c007000a191c31889dd0c4638dc4fa816f11c6154407b80cb139216ac2d18dae801f000c002400b800e2514174805c800b001c4dd82e505de2514004886c8003003c000849b000e004c3c080010936003c0098021002e1094002800700461d046528dab006a0964028800b005a2c741ad80708017000424d800f0026008400b84250e8236ac028848b000a00bc00d8259194a00d40058007004e0d5c03a8bcf057613b402240238002126c00780130042005c2128005000e00c401180451b1a0a24107821102fa05640df819f0c6a0274265837709da018a018c0010936003c0108017022a0ccc107826b074100b625a80071a0203bc245802d05a626944d38047132d00b64fc89fd008e27ba011c0070576002c03f802700ea006c0118dab0216045c3a48b28804f001c4e389648047001c00d8dab092e1d2459581071781006e12c8350802f001c07c8917000e03e4011400f8002126c00180208003003c001800100262314003801300022802009c0070065002e00582d305c20b743ff80090fb1002e003880d05da) (ReplayFast.packedGroup 4 0x844dd400d806e005418480cf00260b94005854b000e0034017812b0ae626dc4d9802900761be40c88e5311a626bc1e883f8801b00dc0098035001a0174324800b000e15cc01f80a913fe277400e89fa801b004c0058037001a11bc00a8309000e00f42b989f113fe27a400f89d4802b00dc00980330c3a001c00a803f03c2203a01fc00d08de001c01f864913e2001c4f480071392001c01889dc807f001c4f884f30016152c00389d500a6272200ac2e5002900ce009861d006e0b9400580071c5a00fc2b98033100626dc4d989b1041611fc4d6802d86b209ec464802c806700fc003880f002600dc006849d001638b430e80071a1e05a470e81c30506081c07f804f07020e84019403f80261874289800b006a001c05287d10386343c2f48576807b00d402e403b820a17f405f4037800e251201ac2dd000e0ba44a24029892214e2010c003001a337c4a2800d007a00dc0d68db919be25fc079836d08fe2c1c6058a8117a1004600189a8801b00440068ccf0c1e0084076822a804300fc0088db919be00a41698020805300fc008800d054600dc66f8029038e03a401a89ec805300fc0088037035a36e466f8028806b2f3c1ad827280530a8c04484cd17aa3c24169837d006a317a010c9d908ee2742008c2e90c9a337c1698044801b))) (q (q (ReplayFast.packedGroup 3 0x6400582d305c2005c01c89908033002c16982e1002e2644010849d003600342a58e2d003225e44b6827d12c1006600582d305c2005c4c8849d08de003400d85731c5a13cc00c801f12d2257c0138480803f039c016895c803325c44bd802312c5004e00582d305c2005c4c88021093a006c00685730a9638b44d28999002225fc0788974801b006c00582d305c2005c2b8899e801700d402e800b002615c4006800713e90056729835b014d003601b8013001a005401a805d05ca007c716800b000e15cc4f880cf0016152c00384f3005227644e880191c7900a618480070052016c4e54029800e010a00fc007093a) (ReplayFast.packedGroup 2 0x4c006800b05a60b8400b803d1d7a00544ba8649133e25fc00c8031134a30844b34019933e00744bf401380160b4c1708017007a3af4025400d80160b4c01a885f0036002c16982e1002e264471682d9000e15cc2b8800d0026255c4a8894b08fe0db4079801901ce252200cc49d01fa2c1c60540138026)) (q (ReplayFast.packedGroup 1 0xb74007800180160b4c17080170022333401e8573000e0094299800d09aa000401580ab1952367a008c00b05a60b644ad800b05a6004400582d31332) (ReplayFast.packedGroup 0 0x400180070012220416c8004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23156 : (runProg 6 (evenMask 217) (s23156,get4 s23156 0) p23156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h93 h94 h100 h104 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23156 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4951 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1008,(R (R Z5508 u63 63) u127 127),Z1008,Z1008⟩,⟨(R u104 (R Z2082 u100 100) 104),Z7261,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,(R u57 Z2946 57)⟩,⟨⟨Z298,(R (R Z5126 u63 63) u127 127),Z298,Z298⟩,⟨Z1210,Z5759,Z1210,Z1210⟩,(R u12 Z2252 12),Z3491⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5268,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u62 Z1513 62),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u121 Z2551 121),Z3763⟩,⟨⟨(R u65 Z847 65),(R Z5390 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,Z6831,Z1817,Z1817⟩,Z2735,Z4308⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5011 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1067 93),(R Z5619 u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2161 u46 46),Z7457,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R Z5785 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2291 u76 76),Z3550⟩,⟨⟨Z654,(R (R (R Z5291 u63 63) u109 109) u127 127),Z654,Z654⟩,⟨(R u28 Z1611 28),Z6163,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2640,Z3825⟩,⟨⟨Z904,Z5412,Z904,Z904⟩,⟨Z1894,Z6883,Z1894,Z1894⟩,(R u126 Z2807 126),Z4582⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5062,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),Z5643,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z7585,Z2198,Z2198⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z418 65),Z5198,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R (R Z5813 u63 63) u127 127),Z1386,Z1386⟩,Z2402,Z3653⟩,⟨⟨(R Z704 u94 94),Z5322,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),Z6755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2661,Z3866⟩,⟨⟨Z952,(R Z5458 u114 114),Z952,Z952⟩,⟨(R u104 Z1962 104),Z6913,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2863,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5089,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u71 Z1163 71),(R Z5728 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2235,Z7828,Z2235,Z2235⟩,Z3335⟩,⟨⟨Z485,Z5220,Z485,Z485⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R u104 Z2485 104),Z3718⟩,⟨⟨Z774,(R Z5367 u114 114),Z774,Z774⟩,⟨Z1756,Z6791,Z1756,Z1756⟩,Z2681,Z4150⟩,⟨⟨Z980,(R Z5484 u109 109),Z980,Z980⟩,⟨(R u71 Z2018 71),Z7193,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u104 Z2910 104),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4960 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1017 u92 92),(R Z5602 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2112 121),Z7270,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5147 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1219,(R Z5766 u109 109),Z1219,Z1219⟩,(R u36 Z2256 36),Z3503⟩,⟨⟨(R u12 Z555 12),Z5272,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 Z1519 62),(R (R Z5868 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2581 u54 54),Z3780⟩,⟨⟨Z864,(R Z5395 u109 109),Z864,Z864⟩,⟨(R u36 Z1826 36),Z6859,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2749,Z4334⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5028 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1078,(R (R Z5626 u109 109) u114 114),Z1078,Z1078⟩,⟨Z2166,Z7468,Z2166,Z2166⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z361 71),(R Z5178 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1313,(R (R Z5790 u109 109) u114 114),Z1313,Z1313⟩,Z2310,Z3609⟩,⟨⟨Z666,(R Z5300 u114 114),Z666,Z666⟩,⟨(R u28 Z1618 28),Z6714,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2645,Z3829⟩,⟨⟨(R Z914 u114 114),(R (R Z5416 u63 63) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1919 u109 109),Z6887,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z2821 u114 114),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5070,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5647,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z7605,Z2212,Z2212⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5202 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5821 u109 109),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R Z2426 u63 63),Z3670⟩,⟨⟨(R u7 Z714 7),Z5342,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z6760,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,Z3875⟩,⟨⟨Z966,(R (R Z5463 u63 63) u127 127),Z966,Z966⟩,⟨Z1977,Z7049,Z1977,Z1977⟩,Z2874,(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5099,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5737 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2239,Z3385⟩,⟨⟨(R Z489 u76 76),(R Z5239 u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5848,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2493,Z3735⟩,⟨⟨Z800,Z5373,Z800,Z800⟩,⟨(R (R Z1764 u100 100) u114 114),Z6804,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u36 Z2686 36),(R Z4166 u114 114)⟩,⟨⟨(R u28 Z985 28),(R (R Z5493 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2023 71),Z7198,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2917,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4980,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1022 u92 92),Z5610,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2125 121),Z7279,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z322 71),Z5153,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1226,Z5772,Z1226,Z1226⟩,(R u36 (R u12 Z2260 12) 36),Z3517⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5278,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1578 u63 63),(R (R Z5872 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2586 u54 54),Z3800⟩,⟨⟨Z882,(R (R Z5402 u63 63) u127 127),Z882,Z882⟩,⟨(R u36 Z1833 36),Z6867,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2761,Z4358⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5041 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u54 54),Z5635,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2177,Z7490,Z2177,Z2177⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1341,Z1341⟩,(R Z2320 u46 46),Z3615⟩,⟨⟨Z683,Z5308,Z683,Z683⟩,⟨(R (R Z1653 u92 92) u94 94),Z6740,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2651,Z3837⟩,⟨⟨Z926,Z5434,Z926,Z926⟩,⟨(R Z1923 u109 109),Z6892,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z2848,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,Z7628,Z2222,Z2222⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u12 Z453 12),(R (R Z5207 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1396 28),(R (R Z5826 u109 109) u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R (R Z2452 u79 79) u127 127),Z3677⟩,⟨⟨(R u7 Z723 7),(R Z5346 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z6780,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u36 Z2669 36),Z3879⟩,⟨⟨Z970,Z5470,Z970,Z970⟩,⟨(R u7 Z1995 7),Z7154,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2878,Z4906⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5118,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5745,Z1182,Z1182⟩,Z2243,Z3425⟩,⟨⟨(R u12 Z500 12),Z5243,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u28 Z1412 28),(R (R Z5852 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2507,Z3741⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5379,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1802,Z6810,Z1802,Z1802⟩,Z2701,Z4201⟩,⟨⟨(R u28 Z990 28),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u104 Z2070 104),Z7212,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z2933 57),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4987,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),Z5615,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2151,Z7415,Z2151,Z2151⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z329 71),Z5158,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1231,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1231,Z1231⟩,Z2271,Z3534⟩,⟨⟨Z599,(R (R Z5286 u109 109) u114 114),Z599,Z599⟩,⟨Z1584,Z6041,Z1584,Z1584⟩,Z2623,Z3806⟩,⟨⟨Z892,(R (R (R Z5407 u63 63) u114 114) u127 127),Z892,Z892⟩,⟨(R (R u36 Z1843 36) u40 40),Z6878,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,(R Z2770 u125 125),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5053 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5639 u114 114),Z1114,Z1114⟩,⟨Z2186,Z7514,Z2186,Z2186⟩,(R u121 Z3060 121)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5190,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u28 Z1349 28),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2391 126),Z3645⟩,⟨⟨(R Z699 u94 94),(R (R Z5312 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6749,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2657,Z3860⟩,⟨⟨Z943,Z5441,Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),Z6897,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2852,(R (R (R Z4689 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5083,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1148 7),Z5715,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2226,Z7812,Z2226,Z2226⟩,(R u126 Z3207 126)⟩,⟨⟨Z473,Z5213,Z473,Z473⟩,⟨(R u28 (R u12 Z1400 12) 28),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R (R Z2477 u46 46) u64 64),Z3712⟩,⟨⟨(R u12 Z769 12),Z5350,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u36 Z1724 36),Z6786,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2677,Z4127⟩,⟨⟨Z976,Z5478,Z976,Z976⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7181,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),Z4919⟩⟩,⟨⟨⟨Z290,Z5122,Z290,Z290⟩,⟨Z1203,(R (R Z5752 u63 63) u127 127),Z1203,Z1203⟩,(R u36 Z2247 36),Z3446⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5261,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5857 u114 114),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R u121 Z2544 121),Z3759⟩,⟨⟨(R u1 Z817 1),(R Z5384 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u100 100),Z6815,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2716 u100 100) u114 114),Z4262⟩,⟨⟨Z1000,Z5504,Z1000,Z1000⟩,⟨(R u104 (R Z2077 u100 100) 104),Z7225,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,(R u57 Z2942 57),(R Z4944 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4953,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1009,Z5599,Z1009,Z1009⟩,⟨(R u57 Z2086 57),Z7263,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z304 7),Z5138,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1213,(R (R Z5760 u63 63) u127 127),Z1213,Z1213⟩,(R u36 Z2253 36),Z3498⟩,⟨⟨(R u12 Z551 12),(R Z5269 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 Z1515 62),(R (R Z5865 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2556 u114 114),Z3775⟩,⟨⟨(R u65 Z849 65),(R (R Z5391 u109 109) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1820 36),Z6835,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2740 u54 54),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5015 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,Z5623,Z1072,Z1072⟩,⟨(R Z2162 u46 46),Z7461,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3018⟩,⟨⟨(R u7 Z339 7),(R Z5172 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,Z5786,Z1288,Z1288⟩,(R (R Z2292 u76 76) u100 100),Z3566⟩,⟨⟨Z655,Z5295,Z655,Z655⟩,⟨(R u28 Z1612 28),Z6325,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2642,Z3826⟩,⟨⟨Z907,Z5413,Z907,Z907⟩,⟨Z1897,Z6884,Z1897,Z1897⟩,(R u126 Z2812 126),Z4610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),Z5644,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2200,Z7586,Z2200,Z2200⟩,Z3105⟩,⟨⟨(R u65 Z422 65),Z5199,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5814,Z1387,Z1387⟩,Z2403,Z3654⟩,⟨⟨(R u7 Z707 7),Z5325,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z6756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2662,Z3868⟩,⟨⟨Z954,Z5459,Z954,Z954⟩,⟨(R u104 Z1966 104),Z6926,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2864,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5096 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5730 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2236,Z3337⟩,⟨⟨Z486,(R (R Z5221 u63 63) u127 127),Z486,Z486⟩,⟨(R u28 Z1405 28),(R Z5841 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2487,Z3719⟩,⟨⟨(R u12 Z777 12),Z5370,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6793,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u36 Z2682 36),Z4154⟩,⟨⟨(R u28 Z981 28),(R Z5485 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),Z7194,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2911,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4961,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1018 u92 92),Z5606,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 Z2117 121),Z7274,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z318 71),Z5148,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1222,Z1222⟩,(R u36 (R u12 Z2257 12) 36),Z3505⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5275,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u62 Z1520 62),Z5869,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2582 u54 54),Z3782⟩,⟨⟨Z875,(R (R (R Z5396 u63 63) u109 109) u127 127),Z875,Z875⟩,⟨(R u36 Z1827 36),Z6861,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2755,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5031 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1081,(R Z5628 u109 109),Z1081,Z1081⟩,⟨Z2171,Z7483,Z2171,Z2171⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z362 71),(R Z5179 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z5792 u109 109),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,(R Z2316 u46 46),Z3610⟩,⟨⟨(R Z675 u46 46),(R Z5301 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1623 28),Z6727,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2646,Z3830⟩,⟨⟨(R Z915 u114 114),(R (R Z5417 u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1920,Z6888,Z1920,Z1920⟩,Z2825,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5072 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5648,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,Z7608,Z2213,Z2213⟩,(R Z3121 u92 92)⟩,⟨⟨(R Z436 u89 89),Z5203,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2432,Z3671⟩,⟨⟨(R u7 Z719 7),Z5343,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z6761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,Z3876⟩,⟨⟨Z967,Z5464,Z967,Z967⟩,⟨(R u7 Z1990 7),Z7079,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2875 u127 127),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5100,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5740 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2240,Z3386⟩,⟨⟨(R Z490 u76 76),Z5240,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1409 28),(R (R Z5849 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u104 Z2495 104),Z3737⟩,⟨⟨Z804,Z5375,Z804,Z804⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,Z2688,Z4170⟩,⟨⟨(R u28 Z987 28),(R Z5494 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 Z2058 104),Z7199,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u104 Z2920 104),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4981,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5611 u114 114),Z1023,Z1023⟩,⟨(R Z2131 u109 109),Z7287,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R u71 Z325 71),Z5154,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1227,(R (R Z5773 u63 63) u127 127),Z1227,Z1227⟩,(R u12 Z2261 12),Z3519⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5283,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5961,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,Z2613,Z3801⟩,⟨⟨Z887,(R Z5403 u114 114),Z887,Z887⟩,⟨(R u36 Z1834 36),Z6868,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2764,Z4362⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5044 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5636,Z1103,Z1103⟩,⟨Z2180,Z7498,Z2180,Z2180⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z366 71),Z5184,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1343 28),Z5800,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u126 Z2386 126),Z3619⟩,⟨⟨Z685,(R (R Z5309 u63 63) u127 127),Z685,Z685⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6744,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2652,Z3840⟩,⟨⟨Z938,(R Z5437 u114 114),Z938,Z938⟩,⟨Z1924,Z6893,Z1924,Z1924⟩,(R Z2849 u63 63),(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z5080 u109 109),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u7 Z1143 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2223,Z7701,Z2223,Z2223⟩,(R u62 Z3183 62)⟩,⟨⟨(R u12 Z456 12),Z5209,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3707⟩,⟨⟨(R u7 Z725 7),Z5347,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z6782,Z1706,Z1706⟩,(R u36 Z2672 36),Z3881⟩,⟨⟨Z971,Z5471,Z971,Z971⟩,⟨(R u7 Z1996 7),Z7156,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2885,Z4908⟩⟩,⟨⟨⟨Z262,(R Z5119 u109 109),Z262,Z262⟩,⟨Z1193,Z5748,Z1193,Z1193⟩,(R u36 Z2244 36),Z3427⟩,⟨⟨(R u12 Z503 12),Z5244,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5854 u114 114),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,(R u57 Z2509 57),Z3754⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5380,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1803,Z6811,Z1803,Z1803⟩,Z2710,(R Z4230 u114 114)⟩,⟨⟨Z993,Z5500,Z993,Z993⟩,⟨(R u104 Z2071 104),Z7220,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z2938 57),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4988,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1051 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2157 u46 46),Z7436,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z332 71),Z5163,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,Z5781,Z1232,Z1232⟩,Z2274,Z3545⟩,⟨⟨(R Z625 u29 29),(R Z5288 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1590 93),Z6043,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2632,Z3820⟩,⟨⟨Z895,Z5409,Z895,Z895⟩,⟨(R (R u36 Z1844 36) u40 40),Z6879,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,(R Z2771 u125 125),Z4546⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5056 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R Z5640 u114 114),Z1115,Z1115⟩,⟨Z2187,Z7553,Z2187,Z2187⟩,(R Z3069 u127 127)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5191 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1358,Z5807,Z1358,Z1358⟩,(R u126 Z2393 126),Z3647⟩,⟨⟨(R Z701 u94 94),Z5317,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z6751,Z1659,Z1659⟩,Z2658,Z3861⟩,⟨⟨Z944,(R (R Z5442 u63 63) u127 127),Z944,Z944⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6898,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z2854,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5085,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2230,Z7813,Z2230,Z2230⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z476,(R Z5216 u114 114),Z476,Z476⟩,⟨(R u28 Z1401 28),(R Z5833 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3713⟩,⟨⟨(R u12 Z770 12),(R (R Z5351 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u36 Z1726 36),Z6787,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u36 Z2678 36),Z4130⟩,⟨⟨Z977,Z5479,Z977,Z977⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7184,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z4922⟩⟩,⟨⟨⟨Z293,Z5123,Z293,Z293⟩,⟨Z1204,(R Z5753 u109 109),Z1204,Z1204⟩,(R u12 Z2249 12),Z3456⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5262 u114 114),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R Z5859 u63 63) u114 114) u127 127),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u121 Z2547 121),Z3760⟩,⟨⟨(R u1 Z823 1),Z5387,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),Z6816,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2717 u100 100),Z4278⟩,⟨⟨Z1002,(R (R Z5505 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u104 (R Z2078 u100 100) 104),Z7241,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,(R u57 Z2943 57),(R Z4946 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4956,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1012,(R Z5600 u109 109),Z1012,Z1012⟩,⟨(R u57 Z2089 57),Z7265,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z305 7),(R Z5142 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1215,(R (R Z5762 u109 109) u114 114),Z1215,Z1215⟩,Z2254,Z3500⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5270,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u62 Z1516 62),Z5866,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2570,Z3776⟩,⟨⟨(R u65 Z853 65),(R Z5393 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1821 36),Z6837,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z2741 u54 54),Z4326⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5019,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5624 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2163,Z7465,Z2163,Z2163⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z340 7),Z5173,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1299 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R Z2293 u76 76) u100 100),Z3568⟩,⟨⟨Z660,(R (R Z5297 u63 63) u127 127),Z660,Z660⟩,⟨Z1614,Z6370,Z1614,Z1614⟩,Z2643,Z3827⟩,⟨⟨(R Z912 u114 114),(R (R Z5414 u63 63) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1903,Z6885,Z1903,Z1903⟩,(R u126 Z2813 126),Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5067 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),Z5645,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,Z7598,Z2207,Z2207⟩,(R Z3118 u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5200 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5815 u63 63) u127 127),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2405,Z3658⟩,⟨⟨(R u7 Z710 7),(R (R Z5326 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z6757,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2663,Z3873⟩,⟨⟨Z958,Z5460,Z958,Z958⟩,⟨Z1969,Z6940,Z1969,Z1969⟩,(R Z2872 u127 127),Z4714⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5097,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2237,Z3382⟩,⟨⟨(R Z487 u76 76),Z5236,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,(R u104 Z2489 104),Z3722⟩,⟨⟨Z798,Z5371,Z798,Z798⟩,⟨(R (R Z1761 u100 100) u114 114),Z6795,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u36 Z2683 36),(R Z4158 u109 109)⟩,⟨⟨Z982,(R Z5486 u109 109),Z982,Z982⟩,⟨(R u71 Z2021 71),Z7195,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u104 Z2914 104),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4964,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1020 u92 92),(R (R Z5607 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2119 121),Z7275,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z319 71),Z5150,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,(R Z5768 u114 114),Z1223,Z1223⟩,(R u12 Z2258 12),Z3506⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5276 u63 63) u127 127),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1553,(R (R Z5870 u63 63) u127 127),Z1553,Z1553⟩,Z2584,Z3784⟩,⟨⟨Z877,Z5400,Z877,Z877⟩,⟨(R u36 Z1828 36),Z6865,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2757,Z4350⟩⟩,⟨⟨⟨Z35,(R (R (R Z5035 u63 63) u109 109) u127 127),Z35,Z35⟩,⟨Z1082,(R Z5630 u109 109),Z1082,Z1082⟩,⟨Z2173,Z7484,Z2173,Z2173⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z363 71),(R Z5180 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5793 u109 109),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R Z2318 u46 46),Z3611⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1630 u64 64),Z6731,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2647,Z3831⟩,⟨⟨(R Z916 u114 114),Z5432,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1921 u109 109),Z6889,(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z2826,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2219,Z7614,Z2219,Z2219⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z440,Z5205,Z440,Z440⟩,⟨(R Z1393 u89 89),(R (R Z5824 u109 109) u114 114),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3674⟩,⟨⟨(R u7 Z720 7),(R Z5344 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z6762,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2667,Z3877⟩,⟨⟨Z968,(R Z5467 u114 114),Z968,Z968⟩,⟨(R u7 Z1992 7),Z7145,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2876 u127 127),Z4904⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5101 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5741 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2241,Z3388⟩,⟨⟨(R Z492 u76 76),(R Z5241 u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5850,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R u104 Z2498 104),Z3738⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5376 u114 114),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u36 Z1773 36),Z6807,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2697,Z4182⟩,⟨⟨(R u28 Z988 28),(R Z5496 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 Z2059 104),Z7200,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u104 Z2923 104),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4985 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),Z5612,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2136,Z7288,Z2136,Z2136⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z5156 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,(R Z5776 u114 114),Z1228,Z1228⟩,(R u36 (R u12 Z2262 12) 36),Z3525⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5284 u63 63) u127 127),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u93 Z1580 93),Z5963,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2619,Z3803⟩,⟨⟨Z888,(R Z5405 u114 114),Z888,Z888⟩,⟨(R u36 Z1838 36),Z6870,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2766 u125 125),Z4364⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,(R (R Z5637 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2183,Z7499,Z2183,Z2183⟩,(R u121 Z3058 121)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5185,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u28 Z1346 28),(R (R Z5801 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2388 126),Z3620⟩,⟨⟨Z691,Z5310,Z691,Z691⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6746,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2655,Z3854⟩,⟨⟨Z940,Z5438,Z940,Z940⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6894,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R Z2850 u63 63),(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z5081,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u7 Z1145 7),Z5708,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,Z7799,Z2224,Z2224⟩,(R u62 Z3190 62)⟩,⟨⟨Z459,Z5211,Z459,Z459⟩,⟨(R u28 Z1398 28),(R Z5829 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2454,Z3708⟩,⟨⟨Z758,Z5348,Z758,Z758⟩,⟨Z1712,Z6784,Z1712,Z1712⟩,(R u36 Z2674 36),Z4114⟩,⟨⟨(R u28 Z972 28),(R (R Z5472 u63 63) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1997 7),Z7167,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4914⟩⟩,⟨⟨⟨Z267,Z5120,Z267,Z267⟩,⟨Z1195,(R (R Z5749 u63 63) u127 127),Z1195,Z1195⟩,Z2245,Z3428⟩,⟨⟨Z519,Z5245,Z519,Z519⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5855 u114 114),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨Z811,(R (R Z5381 u63 63) u127 127),Z811,Z811⟩,⟨Z1805,Z6812,Z1805,Z1805⟩,(R (R Z2713 u100 100) u114 114),Z4246⟩,⟨⟨Z997,(R (R Z5502 u63 63) u127 127),Z997,Z997⟩,⟨(R u104 Z2072 104),Z7223,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z2939 57),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4989,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1058 93),(R Z5617 u109 109),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2159 u46 46),Z7437,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5166 u109 109) u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1233,(R (R Z5782 u63 63) u127 127),Z1233,Z1233⟩,Z2280,Z3546⟩,⟨⟨(R u93 Z631 93),(R Z5289 u109 109),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6138,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2634,Z3823⟩,⟨⟨Z901,Z5410,Z901,Z901⟩,⟨Z1871,Z6880,Z1871,Z1871⟩,(R u126 Z2800 126),Z4570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5057,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z5641 u114 114),Z1121,Z1121⟩,⟨Z2188,Z7563,Z2188,Z2188⟩,Z3071⟩,⟨⟨Z387,(R (R Z5192 u63 63) u127 127),Z387,Z387⟩,⟨Z1384,Z5809,Z1384,Z1384⟩,(R u126 Z2394 126),Z3649⟩,⟨⟨(R Z702 u94 94),Z5318,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z6752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2659,Z3862⟩,⟨⟨Z948,Z5454,Z948,Z948⟩,⟨(R u104 Z1951 104),Z6899,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2857,Z4698⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5086,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u71 Z1158 71),(R Z5717 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2233,Z7817,Z2233,Z2233⟩,Z3326⟩,⟨⟨Z483,Z5217,Z483,Z483⟩,⟨(R u28 (R u12 Z1402 12) 28),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R (R Z2479 u40 40) u64 64),Z3715⟩,⟨⟨(R u12 Z771 12),Z5363,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1729,Z6789,Z1729,Z1729⟩,Z2679,Z4138⟩,⟨⟨(R u28 Z978 28),(R (R Z5480 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7189,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2905,Z4926⟩⟩,⟨⟨⟨Z296,Z5124,Z296,Z296⟩,⟨Z1205,Z5754,Z1205,Z1205⟩,(R u36 Z2250 36),Z3458⟩,⟨⟨(R Z543 u76 76),Z5266,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5860 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u121 Z2548 121),Z3761⟩,⟨⟨(R u65 Z840 65),Z5388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z6817,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2718 u100 100) u114 114),(R Z4290 u114 114)⟩,⟨⟨Z1003,Z5506,Z1003,Z1003⟩,⟨(R u104 (R Z2079 u100 100) 104),Z7244,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,(R u57 Z2944 57),Z4949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4957,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1015,Z5601,Z1015,Z1015⟩,⟨(R u57 Z2095 57),Z7268,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z315 7),Z5146,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,(R Z5764 u109 109),Z1217,Z1217⟩,(R u12 Z2255 12),Z3501⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5271 u114 114),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u62 Z1518 62),(R (R Z5867 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2576,Z3778⟩,⟨⟨(R u65 Z856 65),(R Z5394 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),Z6856,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2744 u54 54),Z4330⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5020 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5625 u109 109),Z1077,Z1077⟩,⟨Z2164,Z7467,Z2164,Z2164⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5177 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1302 28),(R (R Z5788 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2294 u76 76) u100 100),Z3570⟩,⟨⟨Z663,(R Z5299 u114 114),Z663,Z663⟩,⟨(R u28 Z1617 28),Z6713,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2644,Z3828⟩,⟨⟨(R Z913 u114 114),Z5415,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1909,Z6886,Z1909,Z1909⟩,(R u126 Z2818 126),Z4616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5068,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5646 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2210,Z7603,Z2210,Z2210⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5201,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5816 u63 63) u127 127),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2423,Z3665⟩,⟨⟨(R u7 Z713 7),Z5341,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z6758,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2664,Z3874⟩,⟨⟨Z964,Z5462,Z964,Z964⟩,⟨Z1975,Z7038,Z1975,Z1975⟩,(R Z2873 u127 127),(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5098,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5736,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2238,Z3384⟩,⟨⟨(R Z488 u76 76),Z5237,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1407 28),(R (R Z5846 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u104 Z2491 104),Z3733⟩,⟨⟨Z799,(R (R Z5372 u63 63) u127 127),Z799,Z799⟩,⟨(R (R Z1762 u100 100) u114 114),Z6798,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u36 Z2685 36),Z4162⟩,⟨⟨(R u28 Z984 28),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2022 71),Z7196,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u104 Z2916 104),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4965 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1021 u92 92),Z5608,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2123 121),Z7277,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R Z5151 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1225,Z5771,Z1225,Z1225⟩,(R u36 Z2259 36),Z3510⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5277 u109 109),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R Z1574 u29 29),(R (R Z5871 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2585 u54 54),Z3787⟩,⟨⟨Z879,Z5401,Z879,Z879⟩,⟨(R u36 Z1832 36),Z6866,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2758,Z4354⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1087,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1087,Z1087⟩,⟨Z2175,Z7488,Z2175,Z2175⟩,(R u121 Z3046 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5181 u114 114),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5794 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2319 u46 46),Z3613⟩,⟨⟨Z679,Z5305,Z679,Z679⟩,⟨Z1640,Z6733,Z1640,Z1640⟩,Z2649,Z3833⟩,⟨⟨Z917,Z5433,Z917,Z917⟩,⟨(R Z1922 u109 109),Z6890,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z2837,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5075,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5650,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2220,Z7615,Z2220,Z2220⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u12 Z452 12),Z5206,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1395 28),(R (R Z5825 u109 109) u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3675⟩,⟨⟨(R u7 Z722 7),Z5345,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z6763,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2668,Z3878⟩,⟨⟨Z969,Z5469,Z969,Z969⟩,⟨(R u7 Z1993 7),Z7148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2877 u127 127),Z4905⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5117,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2242,Z3390⟩,⟨⟨(R u12 Z499 12),Z5242,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5851 u63 63) u127 127),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,(R Z2503 u128 128),Z3739⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5378,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1791,Z6809,Z1791,Z1791⟩,Z2699,Z4190⟩,⟨⟨Z989,(R Z5497 u114 114),Z989,Z989⟩,⟨(R u104 Z2064 104),Z7201,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z2926 u128 128),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5614,Z1046,Z1046⟩,⟨Z2145,Z7292,Z2145,Z2145⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z328 71),(R Z5157 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1230,(R Z5777 u114 114),Z1230,Z1230⟩,Z2269,Z3531⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5285 u109 109),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u93 Z1581 93),Z6030,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2620,Z3805⟩,⟨⟨Z891,(R Z5406 u114 114),Z891,Z891⟩,⟨(R (R u36 Z1839 36) u40 40),Z6872,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,(R Z2767 u125 125),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5050 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1109,(R Z5638 u114 114),Z1109,Z1109⟩,⟨Z2185,Z7508,Z2185,Z2185⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5189 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1347 28),(R Z5805 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2390 126),Z3644⟩,⟨⟨Z696,(R (R Z5311 u63 63) u127 127),Z696,Z696⟩,⟨(R (R Z1656 u94 94) u128 128),Z6748,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2656,Z3859⟩,⟨⟨Z942,Z5440,Z942,Z942⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6895,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R Z2851 u63 63),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5082 u114 114),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1146 7),Z5710,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2225,Z7801,Z2225,Z2225⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z472,Z5212,Z472,Z472⟩,⟨(R u28 Z1399 28),(R Z5830 u109 109),(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3710⟩,⟨⟨Z762,Z5349,Z762,Z762⟩,⟨(R u36 Z1723 36),Z6785,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u36 Z2676 36),Z4126⟩,⟨⟨(R u28 Z975 28),Z5477,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7168,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R Z2900 u54 54) u64 64),(R Z4915 u114 114)⟩⟩,⟨⟨⟨Z289,(R Z5121 u114 114),Z289,Z289⟩,⟨Z1197,(R (R Z5751 u63 63) u127 127),Z1197,Z1197⟩,(R u12 Z2246 12),Z3443⟩,⟨⟨Z535,(R (R Z5246 u63 63) u127 127),Z535,Z535⟩,⟨(R u93 Z1487 93),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u57 Z2518 57),Z3758⟩,⟨⟨(R u1 Z814 1),(R Z5382 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z6814,Z1808,Z1808⟩,(R (R Z2715 u100 100) u114 114),Z4254⟩,⟨⟨Z999,Z5503,Z999,Z999⟩,⟨(R u104 Z2076 104),Z7224,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u57 Z2940 57),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4990 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1064 93),Z5618,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2160,Z7440,Z2160,Z2160⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z334,(R Z5168 u109 109),Z334,Z334⟩,⟨Z1234,Z5784,Z1234,Z1234⟩,(R (R Z2290 u76 76) u100 100),Z3547⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5290 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1606,Z6162,Z1606,Z1606⟩,Z2637,Z3824⟩,⟨⟨Z902,(R (R Z5411 u63 63) u127 127),Z902,Z902⟩,⟨Z1879,Z6881,Z1879,Z1879⟩,(R u126 Z2806 126),Z4578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5060,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5642 u63 63) u114 114) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z7584,Z2189,Z2189⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z415 65),Z5197,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R (R Z5810 u63 63) u127 127),Z1385,Z1385⟩,Z2401,Z3651⟩,⟨⟨(R Z703 u94 94),(R Z5321 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z6753,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2660,Z3863⟩,⟨⟨Z950,Z5455,Z950,Z950⟩,⟨(R u104 Z1953 104),Z6900,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2858,Z4702⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5087 u63 63) u127 127),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u71 Z1161 71),(R (R Z5724 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2234,Z7827,Z2234,Z2234⟩,Z3331⟩,⟨⟨Z484,Z5218,Z484,Z484⟩,⟨(R u28 Z1403 28),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3716⟩,⟨⟨Z773,Z5364,Z773,Z773⟩,⟨Z1743,Z6790,Z1743,Z1743⟩,(R u36 Z2680 36),Z4146⟩,⟨⟨(R u28 Z979 28),(R Z5481 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),Z7190,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u104 Z2907 104),Z4927⟩⟩,⟨⟨⟨Z297,Z5125,Z297,Z297⟩,⟨Z1207,Z5756,Z1207,Z1207⟩,(R u36 (R u12 Z2251 12) 36),Z3489⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5267 u63 63) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R Z5861 u63 63) u114 114) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u121 Z2550 121),Z3762⟩,⟨⟨(R u65 Z843 65),(R (R Z5389 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),Z6827,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2719,Z4306⟩,⟨⟨Z1006,(R (R Z5507 u63 63) u127 127),Z1006,Z1006⟩,⟨(R u104 (R Z2081 u100 100) 104),Z7258,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u57 Z2945 57),Z4950⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23156 ok23156)
