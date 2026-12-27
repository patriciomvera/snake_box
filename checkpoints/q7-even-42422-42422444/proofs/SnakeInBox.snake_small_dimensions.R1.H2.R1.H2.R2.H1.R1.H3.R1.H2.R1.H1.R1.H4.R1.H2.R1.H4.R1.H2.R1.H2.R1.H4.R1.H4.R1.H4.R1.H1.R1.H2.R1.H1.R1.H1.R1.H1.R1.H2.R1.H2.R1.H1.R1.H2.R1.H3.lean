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
private def s23239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733701544968220) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 8633941017687197483062) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480269) (lf 8191327221019652587528) (lf 15906480269) (lf 15906480269)) (lf 2040040)) (node (node (lf 112710479126669) (lf 8855247895680004816936) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 8855473085556978401338) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 8191327227616722354196) (lf 1777753) (lf 1777753)) (lf 3408201)) (node (node (lf 5838725143) (lf 837764094731173932) (lf 5838725143) (lf 5838725143)) (node (lf 8120623157) (lf 9150593983432754987092) (lf 8120623157) (lf 8120623157)) (node (lf 6913040483) (lf 7453340383171314171946) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 123705863938193) (lf 864790090541957172) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (lf 1071986469458493610) (lf 1080963975187660854))) (node (node (node (lf 1204363) (lf 837755299309240348) (lf 1204363) (lf 1204363)) (node (lf 128104984289417) (lf 963870381855916086) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714443) (lf 8559955859918876213260) (lf 16040714443) (lf 16040714443)) (lf 3514795)) (node (node (lf 1695889) (lf 9150449844055423057960) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 8855392024062220468288) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120967257) (lf 7453250300183650320406) (lf 8120967257) (lf 8120967257)) (lf 3490133)) (node (node (lf 172041) (lf 105564659515436) (lf 172041) (lf 172041)) (node (lf 11511308769138041061416) (lf 1117010363385938006) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 61029808136231) (lf 8781623061066245931070) (lf 61029808136231) (lf 61029808136231)) (lf 810740300963545128)) (node (node (lf 1368227) (lf 112162266251316) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 8781316786604770230280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192090855) (lf 1117010364392734806))) (node (node (node (lf 11074117765) (lf 9150539909450900865052) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 8855473083357955145782) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107603027) (lf 8560054939110678544396) (lf 6107603027) (lf 6107603027)) (lf 3211559)) (node (node (lf 11879456905) (lf 123156577386536) (lf 11879456905) (lf 11879456905)) (node (lf 7084346957107568115856) (lf 8634112159970596012096) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12765696389844703002650) (lf 8191102050933888303130) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3391845)) (node (node (lf 18143888187405) (lf 8855446056262632734764) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074925) (lf 15033204832) (lf 4094074925) (lf 4094074925)) (lf 66528037642343) (lf 810742500255236140)) (node (node (lf 810742502202319010) (lf 1008905279020679220) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973254153) (lf 7969714090555602108424) (lf 5973254153) (lf 5973254153)) (lf 1657386792662138928) (lf 1117019160485757030))) (node (node (node (lf 79174032212100) (lf 7527046293573482151976) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 954865382295502906) (lf 130304007577765) (lf 130304007577765)) (node (lf 990910679573102740) (lf 7969714097152671875092) (lf 990910679573102740) (lf 990910679573102740)) (lf 3522869)) (node (node (lf 5704491029) (lf 810742497637990444) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950764670996) (lf 1035940071327170636) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 15034212558) (lf 7231979450987862016036) (lf 15034212558) (lf 15034212558)) (lf 3342703)) (node (node (lf 4228128799) (lf 819754094939258932) (lf 4228128799) (lf 4228128799)) (node (lf 4362592305) (lf 8855491124144743727206) (lf 4362592305) (lf 4362592305)) (lf 136904835915945) (lf 1116991671687872523)) (node (node (lf 127005875364007) (lf 131953475846196) (lf 127005875364007) (lf 127005875364007)) (node (lf 927853687049044106) (lf 7969786148149640167432) (lf 927853687049044106) (lf 927853687049044106)) (lf 974931) (lf 6641602571436743295004)))) (node (node (node (node (lf 548875) (lf 9150395794262824747036) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 7822338321638029361206) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 5682263784414951669772) (lf 5302214727) (lf 5302214727)) (lf 1007723)) (node (node (lf 6346382602072256233604) (lf 819747497869492264) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 9150666026733141884986) (lf 12819243183) (lf 12819243183)) (node (lf 6510288983) (lf 7010483406417541988374) (lf 6510288983) (lf 6510288983)) (lf 3244363)) (node (node (lf 100065692762246) (lf 8855274919476792344620) (lf 100065692762246) (lf 100065692762246)) (node (lf 450601) (lf 1117009263874310228) (lf 450601) (lf 450601)) (node (lf 7181492323) (lf 7231979457584931782704) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 123156108116112) (lf 8633941016587685855284) (lf 123156108116112) (lf 123156108116112)) (node (lf 5704884293) (lf 6272523563778688778248) (lf 5704884293) (lf 5704884293)) (lf 15906726093) (lf 12214919222))) (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 9150548930943806783542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101190349) (lf 6272568601973985820684) (lf 15101190349) (lf 15101190349)) (lf 3244303)) (node (node (lf 1695879) (lf 7896161319033439420456) (lf 1695879) (lf 1695879)) (node (lf 106114751783081) (lf 963875880085143616) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709622509781) (lf 7305766419586253045782) (lf 123709622509781) (lf 123709622509781)) (lf 3359067)) (node (node (lf 729097) (lf 954857685714108460) (lf 729097) (lf 729097)) (node (lf 11585104751533025091626) (lf 131955757547606) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 131407277777063) (lf 8560262135479863541828) (lf 131407277777063) (lf 131407277777063)) (lf 954855489039663144)) (node (node (lf 55528357437477) (lf 954862083760619572) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 7010438362724686807048) (lf 127008023109831) (lf 127008023109831)) (lf 132507192058031) (lf 1138778))) (node (node (node (lf 13221798021) (lf 10469720092) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 131953610063926) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308436063486623764) (lf 8560262104693537964044) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326247)) (node (node (lf 1450129) (lf 11275108392) (lf 1450129) (lf 1450129)) (node (lf 1499317) (lf 131954281152576) (lf 1499317) (lf 1499317)) (node (lf 15101305037) (lf 8781442900588476366880) (lf 15101305037) (lf 15101305037)) (lf 3539301)) (node (node (lf 10478020865789331144716) (lf 1116987273641754668) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356244535) (lf 128657893703776) (lf 35738356244535) (lf 35738356244535)) (lf 66528037642341) (lf 1053936880133685292)) (node (node (lf 810742502202318980) (lf 12080332852) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12101532535097922191368) (lf 6272631650169745866760) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 16175194349) (lf 1117024658043895920))) (node (node (node (lf 106507) (lf 8264916056523206393896) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 117660227125306) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 7010501419716539875348) (lf 52232641372183) (lf 52232641372183)) (lf 3440955)) (node (node (lf 117108525670547) (lf 9150395803058917769260) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309031) (lf 9150621000632472748108) (lf 4228309031) (lf 4228309031)) (node (lf 193520556818520) (lf 7969786164642314584102) (lf 193520556818520) (lf 193520556818520)) (lf 3482023)) (node (node (lf 4228112407) (lf 7896044232040197341236) (lf 4228112407) (lf 4228112407)) (node (lf 4362477601) (lf 136354877866086) (lf 4362477601) (lf 4362477601)) (lf 136355080093864) (lf 918834388602028086)) (node (node (lf 8486322024707295297670) (lf 7822257256844736544822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 8560145008904202862600) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13651140118578578866258) (lf 774704904525938716)))) (node (node (node (node (lf 1106053) (lf 7527091322972686172188) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 112162400469046) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 6272559594774731063308) (lf 7449731143) (lf 7449731143)) (lf 958525)) (node (node (lf 7527046286980775231620) (lf 8633913988392851816488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 918839883811356736) (lf 16040452267) (lf 16040452267)) (node (lf 729175) (lf 8191075027137100775446) (lf 729175) (lf 729175)) (lf 3391821)) (node (node (lf 2214780949) (lf 7822284272944942678060) (lf 2214780949) (lf 2214780949)) (node (lf 8120705077) (lf 9150639019429028773972) (lf 8120705077) (lf 8120705077)) (node (lf 13134604255219359170596) (lf 7453367415764194721854) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3539325)) (node (node (lf 1335331) (lf 7822338320538517733428) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 5903624711100845686792) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 12483387450))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 12214550582) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101173905) (lf 6125012663782550487052) (lf 15101173905) (lf 15101173905)) (lf 3277079)) (node (node (lf 3288473613) (lf 116559507521576) (lf 3288473613) (lf 3288473613)) (node (lf 97318390276241) (lf 117660629778496) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117015867454570708) (lf 8781505945485701529622) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3318163)) (node (node (lf 837755303000948874) (lf 9150539918246993887276) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819325083) (lf 819290) (lf 12819325083) (lf 12819325083)) (lf 130857454854310) (lf 92368305684520)) (node (node (lf 88255274414891845003001860) (lf 9150539922645040398388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575865442438) (lf 8191029983444245594120) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1080995317913796782) (lf 126452897726564))) (node (node (node (lf 581639) (lf 9150638988642703196188) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 864793389747929146) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237829) (lf 7010438369321756573716) (lf 121510599237829) (lf 121510599237829)) (lf 3326251)) (node (node (lf 10403094675) (lf 9150666016837537234984) (lf 10403094675) (lf 10403094675)) (node (lf 1532087) (lf 8634031101774372962380) (lf 1532087) (lf 1532087)) (node (lf 14832738461) (lf 8560262115688654241824) (lf 14832738461) (lf 14832738461)) (lf 3342697)) (node (node (lf 121506572181645) (lf 8855491092258906521644) (lf 121506572181645) (lf 121506572181645)) (node (lf 11732412989545260630046) (lf 1117019159478976612) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7047258153) (lf 837768496066019380)) (node (node (lf 88859811120685952419553286) (lf 1080962874132430900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 6494001586253917896712) (lf 58829979623499) (lf 58829979623499)) (lf 16175177961) (lf 16644137080))) (node (node (node (lf 1269899) (lf 9150359772062875484200) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 8486511182484352008250) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881991) (lf 7969759133148945661972) (lf 122610110881991) (lf 122610110881991)) (lf 3309887)) (node (node (lf 117110136348821) (lf 7822239236948668891180) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292327) (lf 8265105231896812109908) (lf 12819292327) (lf 12819292327)) (node (lf 15101321433) (lf 8191210143922015158310) (lf 15101321433) (lf 15101321433)) (lf 3506547)) (node (node (lf 53328528793629) (lf 8486340042399976734772) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953567392) (lf 675614718748180488) (lf 12953567392) (lf 12953567392)) (lf 61030076604459) (lf 963870384875814966)) (node (node (lf 22542605918217) (lf 9150422830154240180278) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 7969876220142187741192) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 958517) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 7084387479601361141788) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 8634031089679745056822) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827023) (lf 7305577262904345001996) (lf 1827023) (lf 1827023)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 864783493472190504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 7896161332227578953792) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 7305658333195195957270) (lf 6510288981) (lf 6510288981)) (lf 3375445)) (node (node (lf 188425) (lf 8486367059599694495788) (lf 188425) (lf 188425)) (node (lf 532521) (lf 1117010363385856086) (lf 532521) (lf 532521)) (node (lf 1892455) (lf 7969903271426765963326) (lf 1892455) (lf 1892455)) (lf 954848892238331932)) (node (node (lf 11208532131) (lf 8486421107193269551156) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 7231790284410349322248) (lf 116561454579844) (lf 116561454579844)) (lf 61030076833871) (lf 1117004867103031372))) (node (node (node (lf 10000343173) (lf 954848889621086236) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 1053942375477182518) (lf 129204361732267) (lf 129204361732267)) (node (lf 131955221430416) (lf 7453205258689818394636) (lf 131955221430416) (lf 131955221430416)) (lf 3522845)) (node (node (lf 10805715085) (lf 117659019165736) (lf 10805715085) (lf 10805715085)) (node (lf 106114751733905) (lf 1035933474257403968) (lf 106114751733905) (lf 106114751733905)) (node (lf 136354476007638) (lf 8191327228716233981974) (lf 136354476007638) (lf 136354476007638)) (lf 3473761)) (node (node (lf 18143888236557) (lf 117659287601196) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 15704342618) (lf 4094124061) (lf 4094124061)) (lf 1908841) (lf 1116985075893731368)) (node (node (lf 99517413531813) (lf 8486466143189543338036) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159879) (lf 7969687068957837836296) (lf 7047159879) (lf 7047159879)) (lf 1076488969238724782) (lf 819207))) (node (node (node (lf 1630343) (lf 6641602578033813061672) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 105565599039546) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960776315076) (lf 6051225691885624573972) (lf 120960776315076) (lf 120960776315076)) (lf 3244337)) (node (node (lf 1269907) (lf 7084360466799689891884) (lf 1269907) (lf 1269907)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 53332690034719) (lf 8560054952304818077732) (lf 53332690034719) (lf 53332690034719)) (lf 3457387)) (node (node (lf 990878240020267148) (lf 131952938975276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105565935583414) (lf 15704342628) (lf 105565935583414) (lf 105565935583414)) (lf 8121032745) (lf 963869285632622644)) (node (node (lf 127005338443943) (lf 126455917625396) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813212455107) (lf 8560036922513145774088) (lf 113813212455107) (lf 113813212455107)) (lf 1085498367919587504) (lf 6862945485923151052828))) (node (node (node (lf 42333143965709) (lf 7822230227550390878248) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 122060287959238) (lf 8560081965106489327636) (lf 122060287959238) (lf 122060287959238)) (lf 3227975)) (node (node (lf 954862087519248530) (lf 100067101294636) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 104465886920854) (lf 1053958868151517268) (lf 104465886920854) (lf 104465886920854)) (node (lf 123709890961569) (lf 8560262118987189125158) (lf 123709890961569) (lf 123709890961569)) (lf 3424633)) (node (node (lf 53328528777233) (lf 102266661453876) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 972858891627593748) (lf 4765294659) (lf 4765294659)) (lf 131407546245323) (lf 100064887078966)) (node (node (lf 2751782921) (lf 7896071254737473241142) (lf 2751782921) (lf 2751782921)) (node (lf 13758980237) (lf 7969885227341442498568) (lf 13758980237) (lf 13758980237)) (lf 7986798679) (lf 7822230220953321111580))))) (node (node (node (node (node (lf 286727) (lf 8486313007608072929308) (lf 286727) (lf 286727)) (node (lf 2751766537) (lf 8855301946572114755638) (lf 2751766537) (lf 2751766537)) (node (lf 130305886822541) (lf 8560262102494514708488) (lf 130305886822541) (lf 130305886822541)) (lf 2040024)) (node (node (lf 112711552868493) (lf 9150395800859894513704) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (node (lf 5973401685) (lf 8560262109091584475156) (lf 5973401685) (lf 5973401685)) (lf 3424585)) (node (node (lf 5838921751) (lf 837764095402262572) (lf 5838921751) (lf 5838921751)) (node (lf 4362526761) (lf 123159530176596) (lf 4362526761) (lf 4362526761)) (node (lf 7181475939) (lf 7969849217236121141290) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 123708011454621) (lf 8265006135112823734324) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 5682227753418909384712) (lf 13624729795) (lf 13624729795)) (lf 129758144315562) (lf 1080963975456096310))) (node (node (node (lf 1335435) (lf 8633913981795782049820) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 963870382527004726) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972615) (lf 8781316788803793485836) (lf 14966972615) (lf 14966972615)) (lf 3383707)) (node (node (lf 1433739) (lf 105564391079976) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491159056) (lf 9150539929242110165056) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 794713) (lf 7969759134248457289750) (lf 794713) (lf 794713)) (lf 3408215)) (node (node (lf 729109) (lf 9150503889449974857772) (lf 729109) (lf 729109)) (node (lf 1531963) (lf 14362116182) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798918) (lf 8781695118660283990078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 810740301231980584)) (node (node (lf 1400995) (lf 7896161325630509187124) (lf 1400995) (lf 1400995)) (node (lf 118211393151171) (lf 5903633718300100444168) (lf 118211393151171) (lf 118211393151171)) (lf 132507192090831) (lf 14362402902))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 126456051843126) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107619411) (lf 7969786150348663422988) (lf 6107619411) (lf 6107619411)) (lf 3227943)) (node (node (lf 1187977) (lf 1035920280117870632) (lf 1187977) (lf 1187977)) (node (lf 8855234388183685070992) (lf 8855473088855513284672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12765696389844702937114) (lf 6494019613846566944800) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3424613)) (node (node (lf 33537319477261) (lf 9150593961442522431532) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094074909) (lf 9150621011627589025888) (lf 4094074909) (lf 4094074909)) (lf 7584161895) (lf 819749699509993516)) (node (node (lf 774711505958748292) (lf 1053941275965472820) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7046995977) (lf 8191075019440519381000) (lf 7046995977) (lf 7046995977)) (lf 202317723713584) (lf 15435874315))) (node (node (node (lf 756683911430455428) (lf 7822194198753371848744) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304007577741) (lf 8634031091878768312378) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 8191075026037589147668) (lf 1761367) (lf 1761367)) (lf 3211577)) (node (node (lf 5704687637) (lf 8486313016404165951532) (lf 5704687637) (lf 5704687637)) (node (lf 12148056213) (lf 1117004865827799116) (lf 12148056213) (lf 12148056213)) (node (lf 123160269340878) (lf 7969849213937586257956) (lf 123160269340878) (lf 123160269340878)) (lf 3375473)) (node (node (lf 6375612447) (lf 9150404814656219037748) (lf 6375612447) (lf 6375612447)) (node (lf 4362592289) (lf 9150639029324633423974) (lf 4362592289) (lf 4362592289)) (lf 136905372803241) (lf 1116991672963498036)) (node (node (lf 6715398561535624495238) (lf 136351522422836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634004080183119200394) (lf 8560081958509419560968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007715) (lf 6862963500321660567580)))) (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (node (lf 57727649128457) (lf 918834385582129206) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 5903624713299868942348) (lf 6375989323) (lf 6375989323)) (lf 1007707)) (node (node (lf 7526974222789667537028) (lf 8633895973994342301736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 7231844335302459260950) (lf 66526963769431) (lf 66526963769431)) (lf 3293515)) (node (node (lf 117657878806662) (lf 9150422824656682041388) (lf 117657878806662) (lf 117657878806662)) (node (lf 8120623145) (lf 14227898452) (lf 8120623145) (lf 8120623145)) (node (lf 55531981545509) (lf 7969849220534656024624) (lf 55531981545509) (lf 55531981545509)) (lf 3441021)) (node (node (lf 123158188531868) (lf 8855301945472603127860) (lf 123158188531868) (lf 123158188531868)) (node (lf 6778626117) (lf 6493884492663606050824) (lf 6778626117) (lf 6778626117)) (lf 15906726061) (lf 12214951990))) (node (node (node (lf 1597603) (lf 7822284264148849655836) (lf 1597603) (lf 1597603)) (node (lf 1044931881915957384) (lf 117659958689846) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16174932173) (lf 6493929530858903093260) (lf 16174932173) (lf 16174932173)) (lf 3293455)) (node (node (lf 1695919) (lf 954855486019764264) (lf 1695919) (lf 1695919)) (node (lf 132503030849705) (lf 8486466149786613104704) (lf 132503030849705) (lf 132503030849705)) (node (lf 136903762043093) (lf 7969849206241004863510) (lf 136903762043093) (lf 136903762043093)) (lf 3391835)) (node (node (lf 1269787) (lf 8486457131592242069548) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091610) (lf 136353804124246) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 128108608413863) (lf 8781695121958818873412) (lf 128108608413863) (lf 128108608413863)) (lf 963862688294420520)) (node (node (lf 55528894308389) (lf 8486457135990288580660) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583311200390) (lf 7231799291609604079624) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407411994831) (lf 1117015862219309152))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974708232082422267924) (lf 5682272796012252938260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3162411)) (node (node (lf 1204243) (lf 9150620980841263448104) (lf 1204243) (lf 1204243)) (node (lf 1532085) (lf 136352327729216) (lf 1532085) (lf 1532085)) (node (lf 15101304989) (lf 7969849211738563002400) (lf 15101304989) (lf 15101304989)) (lf 3359079)) (node (node (lf 88521223348365) (lf 11543543852) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148511) (lf 131956428636256) (lf 34638576148511) (lf 34638576148511)) (lf 7584161893) (lf 1116987274648551468)) (node (node (lf 1368103) (lf 9150593965840568942644) (lf 1368103) (lf 1368103)) (node (lf 1477237858288320520) (lf 6493992579054663139336) (lf 1477237858288320520) (lf 1477237858288320520)) (lf 16175194345) (lf 1117024658312331376))) (node (node (node (lf 352267) (lf 774711501595705384) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 102261293006906) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 7231871355800711905300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522875)) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309015) (lf 9150639015030982262860) (lf 4228309015) (lf 4228309015)) (node (lf 1585320401457315872) (lf 8560081975002093977638) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506545)) (node (node (lf 6375596055) (lf 837768492777685044) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 9150666053121420951658) (lf 106115691323553) (lf 106115691323553)) (lf 1117024664621465768) (lf 918834388870463542)) (node (node (lf 1384489) (lf 7896044233139708969014) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8781505937789120135176) (lf 1679437) (lf 1679437)) (lf 991349) (lf 8633850931400998748188)))) (node (node (node (node (lf 1138821) (lf 819740900799725596) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 7896161326730020814902) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449862223) (lf 6493920523659648335884) (lf 7449862223) (lf 7449862223)) (lf 208915397509180)) (node (node (lf 253969) (lf 102265856147496) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8633995066380284166208) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 8560009908611962896406) (lf 8120901719) (lf 8120901719)) (lf 3440973)) (node (node (lf 188437) (lf 7896071249239915102252) (lf 188437) (lf 188437)) (node (lf 434217) (lf 128657088397396) (lf 434217) (lf 434217)) (node (lf 107598678058756990325784612) (lf 7969876249829001691198) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3383707)) (node (node (lf 2617548835) (lf 7896125296833490157620) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 6051198663690790535176) (lf 117111747289221) (lf 117111747289221)) (lf 1080994218401956012) (lf 1116998270033264704))) (node (node (node (lf 1409359877) (lf 112160655638556) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 9150593966940080570422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174915729) (lf 7010456379322219577356) (lf 16174915729) (lf 16174915729)) (lf 3293463)) (node (node (lf 3288473609) (lf 963862685274521640) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833321) (lf 1053947873035239488) (lf 132503030833321) (lf 132503030833321)) (node (lf 123159866687700) (lf 7969876227838769135638) (lf 123159866687700) (lf 123159866687700)) (lf 3375457)) (node (node (lf 102264984453258) (lf 116559775957036) (lf 102264984453258) (lf 102264984453258)) (node (lf 4362575931) (lf 1117019159478976602) (lf 4362575931) (lf 4362575931)) (lf 127558852591782) (lf 1053934681110429736)) (node (node (lf 95119098552483) (lf 116560312827956) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973270597) (lf 8559964864919107715080) (lf 5973270597) (lf 5973270597)) (lf 8855513644349823500462) (lf 131950455947364))) (node (node (node (lf 1122439) (lf 128653330300956) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 8486367067296275890234) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 7969669061156398088212) (lf 121510599237781) (lf 121510599237781)) (lf 3522861)) (node (node (lf 1220755) (lf 131952670539816) (lf 1220755) (lf 1220755)) (node (lf 1499299) (lf 8855392030659290234956) (lf 1499299) (lf 1499299)) (node (lf 1826911) (lf 6494001601647080685604) (lf 1826911) (lf 1826911)) (lf 3359083)) (node (node (lf 720662262378037388) (lf 9150638997438796218412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405495) (lf 15435874404) (lf 106115691405495) (lf 106115691405495)) (lf 8121098345) (lf 864790093830291508)) (node (node (lf 88859811120685952352403462) (lf 1116991671688265780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 7010510420318724866056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507057856689) (lf 6346436651858344083484))) (node (node (node (lf 1400971) (lf 94569274638376) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 8634085135074296856634) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 8560054943508725055508) (lf 122610110881943) (lf 122610110881943)) (lf 3350935)) (node (node (lf 117110136283269) (lf 819749696892747820) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292311) (lf 8634040113371674230868) (lf 12819292311) (lf 12819292311)) (node (lf 123710025179297) (lf 7969876236634862157862) (lf 123710025179297) (lf 123710025179297)) (lf 3252619)) (node (node (lf 6509830175) (lf 8633913994989921583156) (lf 6509830175) (lf 6509830175)) (node (lf 106115624206496) (lf 675614719150833672) (lf 106115624206496) (lf 106115624206496)) (lf 13355992209000575549514) (lf 100064886997046)) (node (node (lf 3288670247) (lf 102266795671606) (lf 3288670247) (lf 3288670247)) (node (lf 182524098150412) (lf 8560172030501967134728) (lf 182524098150412) (lf 182524098150412)) (lf 8121147495) (lf 6862999529118679597084)))) (node (node (node (node (lf 1204359) (lf 7527109337371195686940) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 8855392018564662329398) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 7453151215494289850380) (lf 1958095) (lf 1958095)) (lf 3318163)) (node (node (lf 1187979) (lf 864783494143279144) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 954868680159297600) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901717) (lf 7969741119849947774998) (lf 8120901717) (lf 8120901717)) (lf 3391829)) (node (node (lf 5972877321) (lf 8633941012189639344172) (lf 5972877321) (lf 5972877321)) (node (lf 8120705065) (lf 14362034262) (lf 8120705065) (lf 8120705065)) (node (lf 61029942616135) (lf 8560199081786545356862) (lf 61029942616135) (lf 61029942616135)) (lf 1116978478555529244)) (node (node (lf 11476967587) (lf 8633995059783214399540) (lf 11476967587) (lf 11476967587)) (node (lf 116561924366468) (lf 7969660047360073564168) (lf 116561924366468) (lf 116561924366468)) (lf 110620845065368920025317422) (lf 1035944471588290644))) (node (node (node (lf 11074084997) (lf 8486457122796149047324) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 1080963973644058678) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429406352) (lf 7969732107153134878732) (lf 131956429406352) (lf 131956429406352)) (lf 3195173)) (node (node (lf 11879456909) (lf 1053934678895706152) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607913) (lf 1053947873035321408) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354476007636) (lf 8560262110191096102934) (lf 136354476007636) (lf 136354476007636)) (lf 3490145)) (node (node (lf 33537319477275) (lf 1116987273641672748) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362575925) (lf 16107044954) (lf 4362575925) (lf 4362575925)) (lf 62129454243941) (lf 11274616839)) (node (node (lf 95119098552453) (lf 8634040095779488186420) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973270537) (lf 7010483398720960593928) (lf 5973270537) (lf 5973270537)) (lf 1974385) (lf 1138788))) (node (node (node (lf 1122313) (lf 6715389554328785485864) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 7822338323837052616762) (lf 130304007577771) (lf 130304007577771)) (node (lf 120960776315028) (lf 6125012668180596998164) (lf 120960776315028) (lf 120960776315028)) (lf 3375413)) (node (node (lf 1220629) (lf 7527082324569524437036) (lf 1220629) (lf 1220629)) (node (lf 4094074917) (lf 1117004865827717196) (lf 4094074917) (lf 4094074917)) (node (lf 12913153249393488019486) (lf 7231916400593078714404) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211631)) (node (node (lf 990879889489035404) (lf 136350985551916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105565935583406) (lf 1117024657037197412) (lf 105565935583406) (lf 105565935583406)) (lf 108807751488355205487820840) (lf 98965375451188)) (node (node (lf 127005875314855) (lf 9150639001836842729524) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509478091) (lf 6494019600652427411464) (lf 129206509478091) (lf 129206509478091)) (lf 974965) (lf 7084306414808068325404))) (node (node (node (lf 42334217805837) (lf 810740297943646248) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 1116994970223149114) (lf 4228243499) (lf 4228243499)) (node (lf 122060287959190) (lf 7231979442191768993812) (lf 122060287959190) (lf 122060287959190)) (lf 3260743)) (node (node (lf 954862087049461892) (lf 7084387488397454164012) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362526773) (lf 1117009263874228308) (lf 4362526773) (lf 4362526773)) (node (lf 15101304993) (lf 7969786166841337839658) (lf 15101304993) (lf 15101304993)) (lf 3449251)) (node (node (lf 53330676293661) (lf 7527136372163099492404) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 765696606900404250) (lf 5033730115) (lf 5033730115)) (lf 131407411765419) (lf 1035927978913873974)) (node (node (lf 7046766631) (lf 8265006136212335362102) (lf 7046766631) (lf 7046766631)) (node (lf 130305886871693) (lf 8191246156226359771144) (lf 130305886871693) (lf 130305886871693)) (lf 7986667575) (lf 7896017197248293535772))))) (node (node (node (node (node (lf 155659) (lf 8633886960198017777692) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 9150449851752004452406) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 8781623031379431981064) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712007896)) (node (node (lf 112711552835717) (lf 98967321215016) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 9150639005135377612858) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 5903651740395191353366) (lf 66526426882133) (lf 66526426882133)) (lf 3490121)) (node (node (lf 84023517546408279781031942) (lf 8486340038001930223660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532535) (lf 1053958868151599188) (lf 532535) (lf 532535)) (node (lf 6778806339) (lf 8560145027595900534826) (lf 6778806339) (lf 6778806339)) (lf 3375485)) (node (node (lf 123708011454609) (lf 864790091213045812) (lf 123708011454609) (lf 123708011454609)) (node (lf 111063963566275) (lf 5903588682303826657288) (lf 111063963566275) (lf 111063963566275)) (lf 130857655943338) (lf 1116992772206690358))) (node (node (node (lf 1597579) (lf 8855274910680699322396) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957412) (lf 8486466144289054965814) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714439) (lf 5682272791614206427148) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 1695883) (lf 7822338313941447966760) (lf 1695883) (lf 1695883)) (node (lf 97318524526761) (lf 116561118134336) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967257) (lf 8191120063133374562326) (lf 8120967257) (lf 8120967257)) (lf 3424599)) (node (node (lf 270345) (lf 7896161321232462676012) (lf 270345) (lf 270345)) (node (lf 34638710399019) (lf 126458199326806) (lf 34638710399019) (lf 34638710399019)) (node (lf 108203214755541699262988326) (lf 7969885260326791331908) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 819747500218302504)) (node (node (lf 1351717) (lf 954862083089530932) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 6051207670890045292552) (lf 127007486173379) (lf 127007486173379)) (lf 132507192090799) (lf 136348770959450))) (node (node (node (lf 11074183301) (lf 8265105201110486532124) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9150639002936354357302) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 8560081960708442816524) (lf 46734814781461) (lf 46734814781461)) (lf 3260711)) (node (node (lf 11879587985) (lf 1080956277062664232) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 126456722931776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765696388194831515674) (lf 7453277327278972731424) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3457381)) (node (node (lf 10478020867438799962132) (lf 123156845821996) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094009373) (lf 126458870415456) (lf 4094009373) (lf 4094009373)) (lf 8121032807) (lf 837764098019508268)) (node (node (lf 810740302977712260) (lf 1080962874132348980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159817) (lf 8560009900915381501960) (lf 7047159817) (lf 7047159817)) (lf 202317723664432) (lf 1117021359509012586))) (node (node (node (lf 92368171745412) (lf 7895981175048344272936) (lf 92368171745412) (lf 92368171745412)) (node (lf 792728653582860428) (lf 9150539925943575281722) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 6272631656766815633428) (lf 48934106488855) (lf 48934106488855)) (lf 3227961)) (node (node (lf 46732801187861) (lf 8633886968994110799916) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148048020) (lf 13691027532) (lf 12148048020) (lf 12148048020)) (node (lf 14967029966) (lf 8560262117887677497380) (lf 14967029966) (lf 14967029966)) (lf 3408241)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 9150666050922397696102) (lf 35738356162593) (lf 35738356162593)) (lf 136355549880550) (lf 12080701492)) (node (node (lf 8486285992611741450374) (lf 7084387493895012302902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576194228362) (lf 7231979435594699227144) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1007699) (lf 7084324429206577840156)))) (node (node (node (node (lf 548899) (lf 6863008536317934354460) (lf 548899) (lf 548899)) (node (lf 7046766601) (lf 918834386253217846) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 6051198665889813790732) (lf 7449731147) (lf 7449731147)) (lf 1007675)) (node (node (lf 7527046280383705464964) (lf 9150404808059149271080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (node (lf 6510288983) (lf 7305631311597431685142) (lf 6510288983) (lf 6510288983)) (lf 3342667)) (node (node (lf 963870385950048390) (lf 102266124582956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 991287) (lf 8634112170965712289876) (lf 991287) (lf 991287)) (node (lf 57731139018789) (lf 8191327243009885143088) (lf 57731139018789) (lf 57731139018789)) (lf 3473789)) (node (node (lf 1008911880453062800) (lf 9150449850652492824628) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6778691653) (lf 5534689829625983565832) (lf 6778691653) (lf 6778691653)) (lf 16175177933) (lf 1053944576715079738))) (node (node (node (lf 7158066364012550996100) (lf 864776897073512476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915941000) (lf 1053942375477100598) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16175079631) (lf 7969669056758351577100) (lf 16175079631) (lf 16175079631)) (lf 3326223)) (node (node (lf 927837190414745734) (lf 954855486690852904) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 132504104607919) (lf 8634040102376557953088) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930391) (lf 8191210135125922136086) (lf 136904298930391) (lf 136904298930391)) (lf 3440987)) (node (node (lf 50031738724379) (lf 8634031084182186917932) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104750433446215706) (lf 15033172058) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 131407143297191) (lf 8560262136579375169606) (lf 131407143297191) (lf 131407143297191)) (lf 92368037167144)) (node (node (lf 55528894341157) (lf 8634031088580233429044) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 7305586267904576503816) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411994799) (lf 15033491552))) (node (node (node (lf 188423) (lf 10469802012) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 7822284280641524072506) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308434414017740820) (lf 5903633724897170210836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195179)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (node (lf 1482915) (lf 7896161338824648720460) (lf 1482915) (lf 1482915)) (node (lf 14832804045) (lf 8560172043696106668064) (lf 14832804045) (lf 14832804045)) (lf 3424615)) (node (node (lf 121506840682645) (lf 8855473077860397006892) (lf 121506840682645) (lf 121506840682645)) (node (lf 96111964126363120197550110) (lf 136354475212896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 62129454227497) (lf 1116987274916986924)) (node (node (lf 88858040197222780681601030) (lf 123157382692916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477237858288304136) (lf 7231862342004387381256) (lf 1477237858288304136) (lf 1477237858288304136)) (lf 132507192074417) (lf 16107266160))) (node (node (node (lf 614411) (lf 8486276985408123666472) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 1116994970223067194) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 7969741118750436147220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244351)) (node (node (lf 99516339626117) (lf 6863008545114027376684) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 136353133035596) (lf 3691307031) (lf 3691307031)) (node (lf 1585320401457315872) (lf 7305766428382346068006) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359091)) (node (node (lf 6375858207) (lf 8264979113515059462196) (lf 6375858207) (lf 6375858207)) (node (lf 106115624206496) (lf 136355146301546) (lf 106115624206496) (lf 106115624206496)) (lf 136355549880488) (lf 954863185621057590)) (node (node (lf 26940786663461) (lf 837769592960401462) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098199620) (lf 7305793433487435923464) (lf 182524098199620) (lf 182524098199620)) (lf 958565) (lf 8855211860285916020764)))) (node (node (node (node (lf 1204357) (lf 9150404801462079504412) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 954863182601158710) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695947) (lf 7010429357724455305228) (lf 1695947) (lf 1695947)) (lf 1941725)) (node (node (lf 385041) (lf 7822284270745919422504) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 9150503900445091135552) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 6272631657866327261206) (lf 6510288981) (lf 6510288981)) (lf 3457357)) (node (node (lf 2214780937) (lf 864785692495446060) (lf 2214780937) (lf 2214780937)) (node (lf 8120606761) (lf 131955623329876) (lf 8120606761) (lf 8120606761)) (node (lf 13134604253569890156580) (lf 8560172060188781084734) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 810733704162213916)) (node (node (lf 2885984291) (lf 8265060178308352278580) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 6493920521460625080328) (lf 116561924366530) (lf 116561924366530)) (lf 1957999) (lf 12886007872))) (node (node (node (lf 2483200005) (lf 7896161312436369653788) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 123157516910646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429406412) (lf 6051252709085342334988) (lf 131956429406412) (lf 131956429406412)) (lf 3391773)) (node (node (lf 3288604689) (lf 963862685945610280) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 12885639232) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454570708) (lf 8560172038198548529174) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408225)) (node (node (lf 1286173) (lf 963864884297777196) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 15435874394) (lf 4094124085) (lf 4094124085)) (lf 1071984270166769830) (lf 1080956278874701864)) (node (node (lf 99517145063587) (lf 963869282344288308) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047012421) (lf 5903651732698609958920) (lf 7047012421) (lf 7047012421)) (lf 1080995317913600174) (lf 136348502524004))) (node (node (node (lf 1237127) (lf 9150666010240467468316) (lf 1237127) (lf 1237127)) (node (lf 11068316684945203691532) (lf 8633941019886220738618) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311307415701) (lf 8559964871516177481748) (lf 119311307415701) (lf 119311307415701)) (lf 3178801)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (node (lf 1499283) (lf 9150539935839179931724) (lf 1499283) (lf 1499283)) (node (lf 53332690034775) (lf 8560036937906308562980) (lf 53332690034775) (lf 53332690034775)) (lf 3391851)) (node (node (lf 990879889489084564) (lf 128654404042796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691405487) (lf 1080992560946430052) (lf 106115691405487) (lf 106115691405487)) (lf 66528037642281) (lf 954862086377865268)) (node (node (lf 100616656707747) (lf 12080414772) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291179273090748661770) (lf 7231871349203642138632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175177905) (lf 6641584557038233780252))) (node (node (node (lf 1663115) (lf 6862999535715749363752) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 8855446063959214129210) (lf 4228259887) (lf 4228259887)) (node (lf 119311441649815) (lf 7231916391796985692180) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 810733704834072708) (lf 8633895976193365557292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282290327) (lf 9150548947436481200212) (lf 12282290327) (lf 12282290327)) (node (lf 15101321377) (lf 7969885243834116915238) (lf 15101321377) (lf 15101321377)) (lf 3375481)) (node (node (lf 4362346525) (lf 8855274923874838855732) (lf 4362346525) (lf 4362346525)) (node (lf 12953452704) (lf 666609718516678668) (lf 12953452704) (lf 12953452704)) (lf 13355992209000575549482) (lf 1008906381418037302)) (node (node (lf 26940786663433) (lf 7527136373262611120182) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980293) (lf 8781532959386884407304) (lf 13758980293) (lf 13758980293)) (lf 8121147479) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335431) (lf 7822257242551085383708) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 9150539923744552026166) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893198023) (lf 7969660049559096819724) (lf 13893198023) (lf 13893198023)) (lf 3416479)) (node (node (lf 1187975) (lf 8633941009990616088616) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 954868680830386240) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 729173) (lf 8560036930209727168534) (lf 729173) (lf 729173)) (lf 3424597)) (node (node (lf 729111) (lf 8855301941074556616748) (lf 729111) (lf 729111)) (node (lf 991297) (lf 9150593984532266614870) (lf 991297) (lf 991297)) (node (lf 61029942616103) (lf 8191327250706466537534) (lf 61029942616103) (lf 61029942616103)) (lf 1116978478823964700)) (node (node (lf 1351843) (lf 8855355988668131672116) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8191020976244990836744) (lf 1630279) (lf 1630279)) (lf 13503521126143666798638) (lf 1117009264881107028))) (node (node (node (lf 13221568645) (lf 8634031075386093895708) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1116992771199893558) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429389968) (lf 8560027917512914272268) (lf 131956429389968) (lf 131956429389968)) (lf 3227941)) (node (node (lf 1187981) (lf 1116985074618417192) (lf 1187981) (lf 1187981)) (node (lf 132503030800529) (lf 1116998268758032448) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232909840411) (lf 6051252716781923729434) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 15944730714125) (lf 11543461932) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575917) (lf 16643981402) (lf 4362575917) (lf 4362575917)) (lf 66527500755045) (lf 11274616843)) (node (node (lf 99517145063557) (lf 8855401024664405458996) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047012361) (lf 7231844327605877866504) (lf 7047012361) (lf 7047012361)) (lf 62129856913457) (lf 1053968765970890854))) (node (node (node (lf 335881) (lf 6862963506918730334248) (lf 335881) (lf 335881)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551593620) (lf 6051252713483388846100) (lf 118761551593620) (lf 118761551593620)) (lf 3424565)) (node (node (lf 1946329107) (lf 7822230229749414133804) (lf 1946329107) (lf 1946329107)) (node (lf 4094074901) (lf 13690945612) (lf 4094074901) (lf 4094074901)) (node (lf 123710025162959) (lf 7969786163542802956324) (lf 123710025162959) (lf 123710025162959)) (lf 3285391)) (node (node (lf 2214846491) (lf 7822239241346715402292) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192430) (lf 16107044964) (lf 105015844192430) (lf 105015844192430)) (lf 136905372803303) (lf 1116991671687872519)) (node (node (lf 127005338427555) (lf 128654940913716) (lf 127005338427555) (lf 127005338427555)) (node (lf 129206375243971) (lf 7231889363602151653384) (lf 129206375243971) (lf 129206375243971)) (lf 1007735) (lf 756690506016423964))) (node (node (node (lf 80999653353768227677749252) (lf 810740298614734888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 12483067962) (lf 7449468971) (lf 7449468971)) (node (lf 118761685827734) (lf 8560145015501272629268) (lf 118761685827734) (lf 118761685827734)) (lf 3293511)) (node (node (lf 954862087519248516) (lf 7822257251347178405932) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691421737) (lf 14227816532) (lf 3691421737) (lf 3691421737)) (node (lf 15101272225) (lf 8560081977201117233194) (lf 15101272225) (lf 15101272225)) (lf 3473785)) (node (node (lf 6510092321) (lf 7822284277342989189172) (lf 6510092321) (lf 6510092321)) (node (lf 5033746499) (lf 909815093511405600) (lf 5033746499) (lf 5033746499)) (lf 130857723322570) (lf 1035927979182309430)) (node (node (lf 57727112241161) (lf 864791190724673590) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 8560181037701221892104) (lf 14832738501) (lf 14832738501)) (lf 2039929) (lf 810733700873879580))))) (node (node (node (node (node (lf 286731) (lf 8855247889082935050268) (lf 286731) (lf 286731)) (node (lf 3288670217) (lf 105565330604086) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 5534689831825006821388) (lf 1695823) (lf 1695823)) (lf 16712007896)) (node (node (lf 112711552966797) (lf 7084369471799921393704) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 128655343566906) (lf 11879702695) (lf 11879702695)) (node (lf 5973401685) (lf 8191048005539336503318) (lf 5973401685) (lf 5973401685)) (lf 3195211)) (node (node (lf 118209782145171) (lf 8633913990591875072044) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120705079) (lf 1080980466318475348) (lf 8120705079) (lf 8120705079)) (node (lf 6778806307) (lf 8781505956480817807402) (lf 6778806307) (lf 6778806307)) (lf 3391869)) (node (node (lf 105563922071696) (lf 8486367063997741006900) (lf 105563922071696) (lf 105563922071696)) (node (lf 1613893) (lf 6051162634893771505672) (lf 1613893) (lf 1613893)) (lf 16175177963) (lf 1116992772475125814))) (node (node (node (lf 1335443) (lf 9150422815860589019164) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 8855401025763917086774) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040845519) (lf 6051207673089068548108) (lf 16040845519) (lf 16040845519)) (lf 3162383)) (node (node (lf 1433735) (lf 918826689671823400) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 963875879414054976) (lf 106114751783085) (lf 106114751783085)) (node (lf 991321) (lf 7969786155846221561878) (lf 991321) (lf 991321)) (lf 3490135)) (node (node (lf 729121) (lf 8265096202707324796972) (lf 729121) (lf 729121)) (node (lf 34638576050203) (lf 128657222615126) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777095) (lf 8560181070686570725444) (lf 131407277777095) (lf 131407277777095)) (lf 918826692020633640)) (node (node (lf 29140078370853) (lf 8265096207105371308084) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044291) (lf 6124994647185017716744) (lf 127008023044291) (lf 127008023044291)) (lf 132507192058063) (lf 1106010))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 128655075131446) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623812) (lf 7231979437793722482700) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309863)) (node (node (lf 1319057) (lf 1116985074618499112) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 9150639008433912496192) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101305045) (lf 7969786161343779700768) (lf 15101305045) (lf 15101305045)) (lf 3506533)) (node (node (lf 10478020867438799962124) (lf 1080958476085919788) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 8855491120846208843872) (lf 1564735) (lf 1564735)) (lf 7047274537) (lf 864785690750451719)) (node (node (lf 810742502000967812) (lf 1116991671688183860) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477237858288320580) (lf 6125057697579801018376) (lf 1477237858288320580) (lf 1477237858288320580)) (lf 132507192107241) (lf 1117021359777448042))) (node (node (node (lf 92368641532038) (lf 774711500924616744) (lf 92368641532038) (lf 92368641532038)) (node (lf 1062946280693907620) (lf 116560715481146) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641470535) (lf 6493992585651732906004) (lf 52232641470535) (lf 52232641470535)) (lf 3359035)) (node (node (lf 99516339626131) (lf 8855247897879028072492) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8634112166567665778764) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 7453250308979743342630) (lf 1843297) (lf 1843297)) (lf 3457393)) (node (node (lf 4228112411) (lf 7822257255745224917044) (lf 4228112411) (lf 4228112411)) (node (lf 4362575921) (lf 131956831289446) (lf 4362575921) (lf 4362575921)) (lf 131957033582760) (lf 12080734260)) (node (node (lf 8486322021408760414342) (lf 7527109351664846848054) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 7969849198544423469064) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 811091) (lf 7822194192156302082076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084369465202851627036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 9150503894947532996662) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 6124985642184786214924) (lf 6375989319) (lf 6375989319)) (lf 1007677)) (node (node (lf 7527046286980976582794) (lf 100066832859176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 7822338327135587500096) (lf 12819226795) (lf 12819226795)) (node (lf 8120901719) (lf 7969714098252183502870) (lf 8120901719) (lf 8120901719)) (lf 3375437)) (node (node (lf 117659959222406) (lf 7527136367765052981292) (lf 117659959222406) (lf 117659959222406)) (node (lf 532533) (lf 126458065109076) (lf 532533) (lf 532533)) (node (lf 13134604255219359170628) (lf 8560262124484747264048) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3506557)) (node (node (lf 123158188531856) (lf 105565196386356) (lf 123158188531856) (lf 123158188531856)) (node (lf 55531042086981) (lf 5682263782215928414216) (lf 55531042086981) (lf 55531042086981)) (lf 16175177901) (lf 1116994971498381370))) (node (node (node (lf 1089541) (lf 8855301932278463594524) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1116992771199811638) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 6051225687487578062860) (lf 16175079629) (lf 16175079629)) (lf 3227927)) (node (node (lf 1187857) (lf 8634031081983163662376) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 9150548936441364922432) (lf 106114751766697) (lf 106114751766697)) (node (lf 136904298930389) (lf 8560145016600784257046) (lf 136904298930389) (lf 136904298930389)) (lf 3277151)) (node (node (lf 50031738740763) (lf 8855392013067104190508) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325099) (lf 131948912345178) (lf 12819325099) (lf 12819325099)) (lf 130857454854342) (lf 92368037249064)) (node (node (lf 88255274378863047984037892) (lf 8855392017465150701620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 7969669054559328321544) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1080995317913796814) (lf 15033524320))) (node (node (node (lf 319495) (lf 9150620974244193681436) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 7896071256936496496698) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486509076) (lf 6051207677487115059220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3309867)) (node (node (lf 10134659219) (lf 9150638995239772962856) (lf 10134659219) (lf 10134659219)) (node (lf 1482899) (lf 8486457149184428113996) (lf 1482899) (lf 1482899)) (node (lf 14832803997) (lf 8191327234213792120864) (lf 14832803997) (lf 14832803997)) (lf 3457383)) (node (node (lf 121506840682637) (lf 9150620983040286703660) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732417495893667069982) (lf 1080990361923141732) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 8121032805) (lf 819754097556504628)) (node (node (lf 88859811084653856798556166) (lf 1035926877187637300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8560027915313891016712) (lf 1663051) (lf 1663051)) (lf 16175194289) (lf 16644104312))) (node (node (node (lf 1155211) (lf 8633850937998068514856) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 12482986042) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 8560036929110215540756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277119)) (node (node (lf 117108525670533) (lf 7084369473998944649260) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 963886874530332756) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769312) (lf 7969849215037097885734) (lf 193520556769312) (lf 193520556769312)) (lf 3391859)) (node (node (lf 1318945) (lf 837768493448773684) (lf 1318945) (lf 1318945)) (node (lf 12953567408) (lf 136355548954736) (lf 12953567408) (lf 12953567408)) (lf 1925227) (lf 954863185889493046)) (node (node (lf 2751782949) (lf 8633913996089433210934) (lf 2751782949) (lf 2751782949)) (node (lf 182524098199564) (lf 7453367386077380771848) (lf 182524098199564) (lf 182524098199564)) (lf 958549) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 954863183272247350) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695943) (lf 7231790286609372577804) (lf 1695943) (lf 1695943)) (lf 1933532)) (node (node (lf 647199) (lf 7896071247040891846696) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 112163071557696) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 6493992586751244533782) (lf 66526963769429) (lf 66526963769429)) (lf 3490125)) (node (node (lf 270359) (lf 864785693166534700) (lf 270359) (lf 270359)) (node (lf 991285) (lf 136353669906516) (lf 991285) (lf 991285)) (node (lf 13134604255219358924836) (lf 8781532989073698357310) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 819740903416971292)) (node (node (lf 2886000675) (lf 918833286741590068) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 7010429355525432049672) (lf 112163408068740) (lf 112163408068740)) (lf 62129856929895) (lf 12886040640))) (node (node (node (lf 9463472261) (lf 8265096193911231774748) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1035927976699265078) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159128408208) (lf 6125039685380314759180) (lf 123159128408208) (lf 123159128408208)) (lf 3440925)) (node (node (lf 9731940489) (lf 9150548923247225389096) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 123158187999296) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354006221012) (lf 7969885235038023893014) (lf 136354006221012) (lf 136354006221012)) (lf 3440993)) (node (node (lf 18143888236565) (lf 9150548925446248644652) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124077) (lf 1117021358502264922) (lf 4094124077) (lf 4094124077)) (lf 130857387475110) (lf 1116985075625295912)) (node (node (lf 99517413499043) (lf 963869283015376948) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294601) (lf 7305604282303086018568) (lf 4765294601) (lf 4765294601)) (lf 1080995317645164718) (lf 136348770959460))) (node (node (node (lf 1368199) (lf 136349911810076) (lf 1368199) (lf 1368199)) (node (lf 11068316686594672459788) (lf 8855301948771138011194) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121510330671253) (lf 8781325800401094754324) (lf 121510330671253) (lf 121510330671253)) (lf 3211569)) (node (node (lf 1237139) (lf 6862999537914772619308) (lf 1237139) (lf 1237139)) (node (lf 1532051) (lf 963882476483821644) (lf 1532051) (lf 1532051)) (node (lf 53332690034767) (lf 7969759141945038684196) (lf 53332690034767) (lf 53332690034767)) (lf 3441003)) (node (node (lf 990879889489084556) (lf 9150666019036560490540) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691372719) (lf 1117021358502264932) (lf 106115691372719) (lf 106115691372719)) (lf 7584161833) (lf 963869285364187188)) (node (node (lf 100617059377319) (lf 9150620987438333214772) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385855918090) (lf 7969741112153366380552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16175145137) (lf 6715371533333206204444))) (node (node (node (lf 1155085) (lf 7084360464600666636328) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 9150593969139103825978) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 7969786154746709934100) (lf 122609976533143) (lf 122609976533143)) (lf 3211591)) (node (node (lf 954848892909928580) (lf 9150404810258172526636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305049) (lf 8191327237512327004198) (lf 15101305049) (lf 15101305049)) (lf 3408249)) (node (node (lf 6509830173) (lf 9150422829054728552500) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 666609718919331852) (lf 1597507) (lf 1597507)) (lf 13355992207350703931434) (lf 100064618643510)) (node (node (lf 57727649128487) (lf 7822284278442500816950) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480331) (lf 7453376393276635529224) (lf 15906480331) (lf 15906480331)) (lf 8121147447) (lf 7527082315773431414812)))) (node (node (node (node (lf 1597575) (lf 8264979100320919928860) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 116560447045686) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972619) (lf 8191020978444014092300) (lf 14966972619) (lf 14966972619)) (lf 3482023)) (node (node (lf 1433745) (lf 8855301938875533361192) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191848) (lf 8634031095177303195712) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120901717) (lf 6494019608349008805910) (lf 8120901717) (lf 8120901717)) (lf 3473749)) (node (node (lf 270357) (lf 9150449846254446313516) (lf 270357) (lf 270357)) (node (lf 991273) (lf 123159664394326) (lf 991273) (lf 991273)) (node (lf 57731273252903) (lf 8560262132181328658494) (lf 57731273252903) (lf 57731273252903)) (lf 10470121500)) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 6912925767) (lf 8559955857719852957704) (lf 6912925767) (lf 6912925767)) (lf 13503521126143398363182) (lf 1117009265149542484))) (node (node (node (lf 10000375941) (lf 8855392004271011168284) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 12214632502) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839167571) (lf 7969759128750899150860) (lf 5839167571) (lf 5839167571)) (lf 3162407)) (node (node (lf 10805715081) (lf 11275026472) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607889) (lf 12885721152) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765696389844703002698) (lf 6125039693076896153626) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3375461)) (node (node (lf 33537051025421) (lf 8634085127377715462188) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362575901) (lf 1080987063388242016) (lf 4362575901) (lf 4362575901)) (lf 7047274597) (lf 11275427880)) (node (node (lf 99517413499013) (lf 117659824472116) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159877) (lf 7453205256490795139080) (lf 7047159877) (lf 7047159877)) (lf 202317723713640) (lf 1080990363466727526))) (node (node (node (lf 756683911430455428) (lf 7084324435803647606824) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390243469) (lf 8265096210403906191418) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574849172) (lf 6125039689778361270292) (lf 120960574849172) (lf 120960574849172)) (lf 3473717)) (node (node (lf 3557007381) (lf 7896017206044386557996) (lf 3557007381) (lf 3557007381)) (node (lf 3557072917) (lf 123158993305676) (lf 3557072917) (lf 3557072917)) (node (lf 15034212566) (lf 8560081973902582349860) (lf 15034212566) (lf 15034212566)) (lf 3309935)) (node (node (lf 2214846487) (lf 819754094268170292) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 16643981412) (lf 1581121) (lf 1581121)) (lf 132506789404841) (lf 1116991672695062580)) (node (node (lf 127005875298467) (lf 9150666023434607001652) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509461699) (lf 7231916385199915925512) (lf 129206509461699) (lf 129206509461699)) (lf 974947) (lf 92369446043676))) (node (node (node (lf 95118293082253) (lf 8486313014205142695976) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 8634112156672061128762) (lf 4228243495) (lf 4228243495)) (node (lf 122060220711062) (lf 7969876226739257507860) (lf 122060220711062) (lf 122060220711062)) (lf 3342663)) (node (node (lf 3691241495) (lf 7896044227642150830124) (lf 3691241495) (lf 3691241495)) (node (lf 450613) (lf 1008922871475208276) (lf 450613) (lf 450613)) (node (lf 1013431976714764448) (lf 7231979454286396899370) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506553)) (node (node (lf 106113677893777) (lf 7896071253637961613364) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 855777395541000234) (lf 13356277955) (lf 13356277955)) (lf 130857723322538) (lf 1053942377691824182)) (node (node (lf 3288670245) (lf 8486367065097252634678) (lf 3288670245) (lf 3288670245)) (node (lf 15906480325) (lf 7969903241739952013320) (lf 15906480325) (lf 15906480325)) (lf 13872496543863466164312) (lf 8264952078723155656732))))))
set_option maxRecDepth 524288 in
private def p23239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1146ba46cd80b237f2361c2791b8515de30485768aeb18242ba45738c1215ca261c60b098512fe30584be8a2717b428945158bda14520e6c04f039908d6035823487ab01b41ea43a180a20e820e9c04f03a5073e02781ce83a3013c0e84105809a04121e9c06d07a50f5e03683d685c317c4170444b8bde112a227c5ef089d11362f7844c889317bc224423780d608da194c60d0651131630584c48983182c260432d8c1a0cb2195c60d0655111e2f784468a2f17b428b450f8bda143a288c5ed0a211af637d86cc8d4b1bec35246838df61a0a348c6fb0d8519d638486908c6b1c2431a46658de6199231ec6f30c79189e38086268cd719d433546618cea1982329c6750ca518e633a86388d771af435d46a78d7a1a9a350c6bd0d411a5e35e86968d0b1af434246d98dd21b62367c6e90d9d1a5637486948d8b1ba436246198e261862369c7130da51b2e38986ca8ce719cc37046d18ce61b42358c6b10dbd1abe36e86ae801f1c0c007463b8e0618ea309c7110c251bc638786128ddb1c3430945e98de217a230cc6ed0bd1003e30c800e9be7013c6f94dad80ae36b26eec60b1bb935f60398d7c9a8f01646a34d51818635426aec0c71ab90f8603a83e0812301bc048408d80de02320f1c05703c50f8e03a83e287cf01d41f341e980ae07a20f3c05703cd079602b81e4848701cc121423d80e608f211fc073047d35060398d40848301cc12043ad80b20eb2087c055021d019e0298066811701bc045408f80de023a086c0550219042e02a810a826301c409843af80b20eba1d8c05907610eae02c83aa9acf0e0c6b34e0d807a358a69ac0571a69382e14b8dd68c97192c11a4e098b12185a703c4011aa9042602a81088caf1644133464d8cae19326f3c4fd0875368e27981888ce3031c21c46438d6219c20b3c27f009e059c6f386431b45381613f8167064e368c1a886438c861bcc336468d8ce61a32031c03b00c5380e10a80c500ae019a700c03d1a9537fe01d8d4a9bfb03246fdc417015937e60648da69bef175c2b34061815a004c0304df589e611f26dac41b0b6902666da80989be709e46d14df1819237ba343c7030d0d37be039828501590f9603a83e49bdb03140c443e980ea0fa26f5c057050e02b226dc4e709b518b631680988c4f189c04c4da59b4a073a377c7090dde17a26f4c5d7058d379e193834c9bcb0d941514db59b6a0742337c6dd0cdd378e2eb82c29bc30a241ae464f8d62193a6efc4750a6d19fe339867e84670c9c1194ddd888613542604d7180ae35c26edc06b046520f641e89ad01c2201241ec0df01c620f26d6c28703c5366602a8dac8c4318843504d71850e3662355c7090d551be637d86f88c5718ac04c469b8e121a6a325c64b1ae20a726ecc31713b9199e01b80b71ac1022605c80888c47188c3334dd7883602b26eac42709c1353e01c8d4e80cb00ec0324dd38de6190a6dbc04d013236dc0824dd18e26199a6e7c0c709fa063a150c64d0cae0a826cfcd9f0541350e2f486131a861bb26d5c5e91b561afa6e6cd690a211c2e38586129b8701ac02781971b8608d43208dcb8e0619326dacdb50c8537260c183749b8f013c6e14dc5871635aa314c629013119e637986788c8f191c358867c9b87065c0e74a8184622a026e0c37d08d20e826dfc03b1ac536f601c8d629ab300ec6a746258076356203ec07d053a189432bc7030cad36ee03a8db9882a02b2317c6f30c5d36de3178db58de618a2044c06f029602226d9c3690539017e029805e9b6302e41ba4daf85120dac1ad4dad819e0422318c6310dba19126d5c7130dd936a605a8da0839301cc0e44da7883202b230dc61b0c8d1b5638486d49b4b191c04c861b0c550726147823e8383070400b81c8826701c40994da3832e0732099c0d50265368614e8d9f813219543808626811300fc0444d9d813e0d726cdc057052636660cc81e28dcf015c149819903c9187e30f86e69b2f01c40994d958956180a040c4d10101188631086fe9b2717cc2a285fe9b2304b40a24d8f8bfe17ac30e86f68c47188c382c7050c25363638384e888d717e41cf846a9b1713ac383c6b50c3b187438386129b1306740164d8781e2116a31bc6370d3b1bec34e4d858aba1802354c7130d510b0606282c08cbb1bec32e4d8386e6360615f82ad015902060bf808102ad35fe2fd848d020611b26bec28f047910f637c86fb0d6d10d621a80a1087935ee2f78483087e111a032c053043e01926bcc4c90311355e1c18d569aef01d420e838307d135d607a8027038935ce150863f8c7e35c638086549adf02840c44d6d814a02a40164d6b8bda145c6b4c6130d861bec3854d6780b210741d549478b1a16444a34d65817e06226b1c0bf1ac3014c0304d5f8b22185a6aec4f51ab7106421d406380a6030410d80629ab3014c10f80629aaf01d420e83e09aab13ec30b4d4980ea0e046a44d53882e01641bf83ac9aa3105c21d4d4f80a6030c0314d4d89ea10642704d4b80a6030c0304d4987ea10541f04d47882e0eaa6a2c4d10c2d350e38987049a83067c11e4d3f8dee1b0638486c09a7b164469dc4c90c2d34e630583d1098920be4178333067e2092417c82f0672295a69bc60d06920ccc1944d35833e0a340f44d338c16135422184be9a63122469745ff8bd617fa697c39f078d) (q (ReplayFast.packedGroup 6 0x1daa2aac1110a9a1cc4184877d0aaa1b0437280a306ba0dbc14c85c08e633b7c3e647238ace18022aac07500e616542cb877f0b1616022a6c53902223b7c300854d0f961e0c18587348a9b15342a485550e61153629c86010e7215343db471f80de01cc157863983720992256cd61044504463c8878b095a044476b871f0c723b5c76487a9025a180c0108013095e03dc27e87228e2f03846734111895a3b5c3c581110e9a1c7438b87a50e9a0cdc76b871d025a1d3c76d87c68e9f132470447179d92028c03780710f3201ec3d2812d184a0bac1ae8c32895b04443e8878b014a026c38b874f0eb2180425684368ee706a428b475980de01c42678d9502b203c417f87588e9f029404d8601031210ec3a1c5d706e91c8e038806f1dd23b54176872318951c5e3a187170f1512b626884ac8e2f118c31c8ec9014a028c1ae84e30e2d18e631c86008e2f01cc03887170e9e0c9c0818ca48e9f32b41768cf08e871ea426a87ae8e2f321c1768cc08c73028c01181e30c4715840f444ad814a026c03a806f004a004c1cc84050ba210ea0a4c2c306e9051e73e8d00826b12b430141119d921d0c09a8ecb061a1c5c3ba86230ee60cdc2f5860d00de01c409686130c721d3c3b5807b184a052408881468e9f04b419b84c91dda3b6c3bf46238ee604b426383370bd6183430986390cd60c5c3a786170c4637143bf832d84620cb26e2c3370c1a161c2c487790f061dac2a48dc48c4704b419b81a505ca036c311824f02913bb603a806f004a004c2c48ee29dd70e3c2874ee9984a0bb46184ecb9dae0c343ba4c85871e1dbe2f484e78d42111a0a2c6a10bd104d63a18135061a139c19b85eb0c1a1c5c0a28ecb0ede1bc435086bb00de01c4277816f02a6036c6808772828b01bc03884cf02b203c418b874e826b1d0c19b85eb0c1a3b2418686130c721dcc096813509ce026c038818902ee05140898c849dcf160c2c285870b6d3b961ae836e8e870c343a14ee387321012770c6c50cbd3b7e0378073056e3b4a76bc06f00e23b5a76ec4c70952116a358c40d0b3e1ac4315475b98ba04e46064723828232120d3c723034e06b439847238e4606a43ad4edb8462188a76cc5030a213b5e265818302ad12fe1e884be9a03126438cc44108911c5638a80e101be1d5238ac71501c61c62673c43f090e1122650c23107a2340465082ef19cd3b560378071197e316c0a08c3096f71bb430f85be8c4718340398071065a2dec3114ed38b1e09a2768c6ed0d8a143a3cbc78b06921e5a70cc60d066e3862767c1b904d53b3603183749d971dbc24b87749d93008408446218c421122763c0a5013610ea738ce710e153b1673e84469d8717ac2ff86f71d831b0430e85e30a213afe146819f03c93af61438199041e079275dc04301192296456838b114938661188e189d731aac35a84ea89e713cc2714eb7881a0df429083a09d6b09fc0b686289d6710941d84eaf850a0964675c19b04792f8e7578be303f233aa758c0bf0e253abe10481f3040e2f626c3c4cb0952361a756c5030a29046e60e811b180d12f62c2858907c10f4e25e83d29d57011407d4ea98a5a07a22cec5710b393a9e039828f0159036606c8d969d4b09c40ca824704693a8e05580a11d43079400b805e9d0b10747424e9f84c63a7605d808c9d370dc40a686169d331344043815a9c5738ac1ba4e97867625e274ac97906822432749c81d067e2932748c2eb19353a3e28085109d1b1b2c35f4e8b8d821442744c4c70c2d03f6263845881f303f400a80f88c6b18d435a4e878b0e185a742c38307590e6e34886d6872b0e5400c839a9d071bb4740c61f0b8939fe05e808c9cfb1a843784e7b8d361b0428785e7088d39e615d85d89cef1bb436c85768cd31a743344e7583060dc2739c6b509d139c634e84489cdf0aec1ba4e6d8c72184a735c0ef08bd06060c080ac9cd3124c2ff4e678af2185a732c2b706e9398e07882e49cc31be436b4e5f855e0dba72ec58b0c2d396e027867d0cf2186c3148007039d189e036840d0c4d396603780b90159395e2688081015a01bc0ab4e558086022a0c6c0c70319369e0638da69ca7132c0ad4037806e022a728c0d50211393e2c884049c9b08746f14e4b8512387c161413181b20b2c09842a1848e06541504e49858602ac21c4e4589a23912723c4cf0c2d39161ff86169c87030437d4e41882e0eb26e1c2631b8538fe21283ac9bd303246f44e3d829e185a71dc5890b0538e62dd859a9c6f0a2c2e682c29c6b01540564e338baa185a718c0c5086e10e42ea8d54831b13d40c64e2f899a185a716c58f04d538ae1448df89c53034c07b4e278b0616d2712c0c11ac1388e2d180ac9c43118c0854e1f8b1a185a70ec10b00520eaa70dc109002a358270cc6230651385e139851d0b7a166a70ac5870b05384e20b84369c23174430b4e0f86fe11c41d54e0580560e5a6fec19d038535ce139851d0b7a35cc0e74de5833a071a6e1c4010119370614b8da5884a02b2150c271054208d26bcc6a70bd135d62c582688c9701ac12381950c951c4e01d805e8e23031c0c4470f89fa1c3606384368e1300ec6b047039ba637ca325c2710c9501f6034807c8e03013c6d24099809e026237dc0391ac11bce0278e04846701ac11946e984ea3792370c40b1b811b7e2688d788dbb) (ReplayFast.packedGroup 6 0x5f6251817c9feb106c21d4ff38a6614c47f8c42507553fbe17d8a149fdb182c59c4feb8ac218127f4c1ad068235aa7dfc60b1f7d3f9e1a983709fcb0e041f34fe38d4a1ab25aac5530a9e2d527e5c5f7148d2ace7e58ab29fc3042423f48f5861a23d27efc33b0682246a7e8c341035a3f427eec4ab08f13f6e32e82e09fb30d043f74fd786760d0448f4f7b862e3dea4b9c973131d1fa61a183410fd13f5669f85fe9fa706b44334fd18e16197434882e10a2a0e1c06d845e9f4f3e9c4d94fcf888624927e6c1ad12613f2e17d8a2c9f930e347e3c78309cf139c3634b19888210fc58c4fc5860228fa7e1c495071a111a7e0c31d131d3efe2208ec49f7b0e3c73d4fbb868206b47a8cf510e153ee618088f89f6b0d047da4fb7868206b42a78f949f6b06b47ca4fb3860e2442694c0c11a513e6e7cd86c69f6306ac4394faf86a63eb615d836e82fb05f43834ec58bde3b12673c5ef0de21a8467342bd9b020dd2155c2bd055602b27d5c54f0f051ce650c82fb153d0fc61f887390a293ea618389849f4f0c0450f4f438d223ccc2884697871e17bc378870b1e861a5c34883f1049e3cb27d2c5630c013e8e1a288ea9f431a447964f9f8082022a422c9b1108a2a8a7cecee105c13e6e350844e941f2a5417d8a0e9f3312ec23c4a91861e2a4273ece7d089d0f8e1c1841d07c53e5e304861c908b0bec50e4485890a21127cac6090a06373241cc6090a0620e27c9c4150875230e2ac854511853e462fa85f714553e3e1868964887b10f42ff4f8d80520fa2735c4cd072639aa36bc6d70d221dfa7c5c33514ad30960c18c249ce71aac7394f89866a29627c3c30f15953e16157826c9f071b4c3714f818052006407d4f7f8bbe17fa7bec43b018e055a7bdc31d13093d5619a8343105120167aa8804889b1a741c6844c9ef30c045164f77889a3dd635086c69ee715043c54f718aa617fa7b7c0c708753db635d84ee9ed710842da4f698d4211327b3c6e50b7d3d9606482c69ec7041c23f4f61871a39ec37b4f5f80920e62359c6a90d652c3e2cb8b0e8a470e7c29141458a1217e40a24f5d8bfe17d44df4f5b871a35ea7acc3ab0a6d2b1e56382fb14893d5e405833f131d207e19a8343103d39de3048e7682f705ec3834f55866a0d0c4114f53900e0ce44ba439b873614427a8c691071a3ab27a7c343067620c27a6c6f70bfd3d2e2a587829e930adc1b74f47833e0a341214f458602286242ac54b10a9207619a834310393d0e30485031ced3d0614885b49d9717dc4b24973860e2592402c9730672201275ac60913b930962658c2480fb02c403e4e4d809e3ad26d9c0b51b6535ce0fb8d728df7030c37d4d918672364211dc58b047534a61438eca9a4b34a469246e981923932119c27b04651b8605a86e880a301443704eed89923bb279fc53b1d1d3aa614a8ea89b8702f46e14d41851a350279ec55f07593cee14880ac9e73107c1f24e0f8846383a12ac1ad04a9339e0718ce69e6f17140b7829906e93cd62b086009e6714e43004f318716143a749c19903cd12f625e857e9ae3083c6b8482b9d260ccc19c882a9e5f211c19c8a689e5b0e3c7564f2b86860d144744f29898e116a793c5f90bea2da25c6c12317193c962a585430aa62d42791c5570aa6231a573c38b15cd02de0c9827f039900de05b80369e43066c0e14f1f80ba235278ec5271c7d3c6e05f806698a716241ee857c8b63132c78345af8b5e02ac2d8423b8476099a0d8c193039a06c431d864097372e6c08c8c529e33121c2468f1789262c0278ac03d1ac13b560608ed49e270cec6a14f118882111a787c6b509dd2ed60c98bb48e0f1c1c27744f789ee185a786c4cf08b53c2e25d8d37899a117a696c5d10ad9349e1188d3697232e441e34bed876e32ca1dcc3b9077e2fb2692cd2d1a4a0f146934d2d87820f0c6964d29876e0ef41dd8d289e13065c3804dc784f2371a5c2c0a9013a0ffc5c2843897fb2ff41d98bf29e0f163c30b4bb583da37125c8c6850dfd2e3e605815f180d2e1600f80110b1a0e5a5c1cb8317222e0409c8b8e97072e0c5c2813d17692e0e0a0813717053c160d685169e070b7c2894f018a02143a77cc05500a63be277fc01f00220e6277ec05900aa014c6008bb108ca2fea778cef10c053bde08e8ba29de33bdc7784ef98c623be408f8efb822e2e3277cc0550c62014c626cba302262e42318c12502420464626410583a618c40824ef781521382778cef11deb02a404e84371c5e3bce054809d0876163421b4ef189663bbe02a805908fd3ba639581030e491db63b6838d0eed3b6e2fc8d7908d53b5611080669d97085402f801703c53716139870099e30b441214cc188ea042a656c1930502073a652cd6d07590d460d081e282cb05b41418350819b05940668104990f034c00b82cd01e9312e0b4810498670c745014c2582ae394c0688d9690731bb436c85728f9b1f3406f80e310711f3640080e113511ebe02a810b004202b23d4c05703ca008c056478b8be617fa3c1c38d0eff140c287477d8716153c2874779892a152c3bac38d1cf511162f384450a291dae0ab8155007e02323acc50f07da1ce634b86c68e6b049409484ee8e63164404382688aab01d403985828a9b1cfc088854d06121df43bc85550a0201bc0398e8f0a1e069413585910716))) (q (ReplayFast.packedGroup 6 0x3fb445d8ab2922b0b2c48a48bb888222ea48aceb5137610fc45d47398e7226b217dc61105ae0bec478c183200a0cc41b842fba0a20b4416582fb11e225744e2895f122927162f68eb891e323c47a1893c92bf0cec822495d88820e347e790131f7d23c628186090bda26d44e2895f087e17ec6d58f4a85f7414416882cb05f522ce28186090bda28842f68eb913650bee459891111ba0bec47845238b2e148a459ca9b12ba0c3c4594a219f763c4c46e48b38c122a6455089f70886152c4594a19835a3e824a5cf511e21245648a8fe3123922ee1c690231fbe3b12457c1350c2122a645488af135a0bf450c48a9917622a44d182fd142522ee22189331366287c4588551116717ec51048ab915622cc45d8a2d05fa270a459c94b116626d24a5c38d087e111c7e3869f0d8a3ab44a5855110f522ae45589a4942b38cc1ba493595fa2bbc49a8ad7136a06b450a4afd95ba24f457e89c9071e10fc0d68f2c84af411c12b442988521392802c6110306132c165902e9443140c2f681ad14413f3e1c6854b1f8d3c4e47889111e2624927ddc4411f9d092629d8597049110c62188429015918467dd861105a20b2c7e2cfc513a93f4603b815a8c233eec3088b5e9f773f4418b8fd11f760b4430882ff14893f467dd82cb13b93d167a289ac9f3b06b41a08f9d1d593eee7e88fbb05a20b2c7c74f399e7240127e8c3171f7741747dd861112b6133c7e8505d859618444f14fd18a0618242f68fd09ffb18247fe505b8722117a82cc049072e00ac0e15057861a23c2824c54f2091415618f8884a0a70bfc4f14f879f0e278a821c1b5037a00b27dccfb911d540e64428301111d40a618889b29f7718445af861112b640a416586110bda40044f18fbb16d940b64f18acb05f6292a814c611162d3fbe18689fc8aeb0c3450042498bda092430e87051f2a1b9436985c1048e15d2124c2490dca1b0436a8ed9049a15d236bc6d70ae93c4e2fd8f128edf17ec3b74fa18bda18247d04fd38bfe34fc76c4fb5863a27da7d8c1ad1f613d467ba8eac9e5b139c79646118c222d047a8861116913d4630882cb128a140c30485ed2086273234bc6090d2d3d0e1a081ad0bda18247a84d798a960e3424e8fc6956f2adc18789cc9443186435f8ed88d4740a45a546118c220b2c16889d505fe28fa308cfed0d460b2c30882d1144235e417f8a469af3365428185ed0e1619746bc8f43035a3ed26bcc93d15fa06b407182e0944327746bc89c88d47184416886a305963fb45918b3113aa28fc22184d50be21874510494b83563f4a351c94b0c220b447f685ed0c3a40b43518b39164e3fbc523502d8a0617b430e870b0d6a40e481684d5091a13a2816d02d127140e649e902d835a3d0a4a5c5ed0c220b441658eb5137e2724221861d0d4640b2308c2cb0c22252a7c1c6850d8d184630882d120b23e0a7dac6011b2a14e481c89329f070b2c4aa8fb51af3365430089b30a7240e24acc37506e20a2437446118c220b2c4a5c94b06822752308c2d120a60b2c4ac861094431a8c6bf461192aa140c82a86110c1e28841a0893911f2110c2fd8d791afd28864df89a108860f44510902c92b30b2c4aa9053059641542688e1f12b20b447c1905720b30d0417f88f8a0af26fc4b284431afe1a8c360854b1db13e0e82b82db11d6093479a8f82a0af3ec41a081a911093ec67d888eaa0ab13544c483411271414e1658fb4a0a3134470f4fb5927a0d044e4495593ba0d044aa495993c20d044ac4f8391d6276429d859704923e0c2ba4eb99e663ed234bc3d10d2d34ce75c8d3284a3094455f439b861e26a2128c30f13a9092628185c1049209441cd8574a09f0c3c4e4504d8bda41226a1c5031a85412e11186230459402e187900a8aeb140c2ba50498c1235a43bf50478ca61b22822c38d1f7d40f61c6877900ba40f27b3c54b0ef23d9a7f1c38d0a9611047e3495d92fa0c144ae446d820617ec22184d51bba3f8c2364da580b23692821c341035a3d0c38550418a7e3a3a81fc38d06823efa7d0cfa10e1540f634083cca0771b1c34283cca073110424a8fc895372a6c4d24f19871e3c6281bc5ed1f2940d67ba8516942b18242f7838f1e5a1b1c36286a10dda111c21f8a14a0670e3c7e3503188f611f421184e0a05f05540ab803f01f540b64df8965131235fa553c29506a11bae37584e894433f8c69943e5882a0f9250acaa7067a24d2459ca2105fa22ca455ca1505fa22aa375c6bb0dd540ae813804302b13fbe22184d51afd2a6e7f78a9a8dc71b2c37150298b2e2d12813c15502b202e404650258bc23b127f6c6091fd93f5e19e870a931b3f5c4c6833d11d1408e4e188e51f7d2be6305860915f12c0e2528b029e3310fc7624f179e2e12542528f1915e93c5e78b849b20453c5e78b8af0a047120c58e50218bee17cc521501f82160be280ec05300ae08aa80dc30d12bd406628485970ae9130e27486b30985405e299852f03b216d24c4c9c909aa26fa472c8e5067a262280ac877067a2162809c8e7067a262a808c0bb0585403e25c8458a01b01c40378158a0170bfc1898886a01317dc2fa89f8a00f063c0ab5003861e400a802cd771fc1400e18b82ff140940063058609166d3ffe1c2802c9ffb1c143548d389ff70c043c44ff985fe1e127fbc2ff149539ce26a8e731a65) (q (ReplayFast.packedGroup 6 0x9c6125827105393fee0d18d7c9fef185c1ff8e33019210e27f1c029002a16241cb4efb823e05bc3188efa9fbf304c606864b18213f46060837499db0bb467647018186019a0cfc58b115103560cf828d03c5003606a810a8013002400687009f8f104c2744fc18cce088a7dfc58f04cd3eee067810c89d713542754fb98092071a7dbc3a70a653b0e2f68ec30bbe17746e64697891e1a5a7d3c1db05f1168e20a85a30af92e465c885fe84770abc11d4fa19a6a08927cecdd106553e3e0248a589f0f18340bb83390e0d3de66d3841708f136e603880c71b713d06039828d015908fe2be823e9dfb15ec7a04cb98566071a3abc69b0d0112362c68e2e885310a477884b888533bc43ab84290152138c3d680551dfa123408c8cb88eaf1d5c18b87a09eaf0cd41954ced85d633b2072c0e5089d3d463068d8e8c4318842ff4f4f8b1e0adc2ec4f4b859207127a2cf4f1ead2b6e2c38ada915f021c4574f43819e042a796c5ed1b151ac603686b09e4f0ba405b46478a423adc32381d09e3317b430e4f13856606e41164ec18bda3b0275cc0e11ce139a62fa8e689d6b03241ba4ead818e375a755c1a50a2d394e18e8a009a170ce430e46378882038422486371b2133ee136826b054e090a66ec317063e21e266bc09f014216d2663c57f1a8214da563c07100de2b1a642c06f00ea10124e2cd2517e227146014c43884611ea61fc3a90b4e14ba61dc793061e1d8a5f1c1831cdd24964928d0b06d2332a194c231065125ce816900312e52e6e0c18e5296cb05fc1ba4b03857626340bf8e6e81a3056c0ab80d11d552bf616a8d9693b7276c5654afb813a02a421b47659e4e1d9257bcce5180607c467c49c1934e3c444e04af5863e2bce186888695af056c0ab80e715ad2bbe3068609150d29be305860d14dd2b6e2d0857e95af01c40164ac78136401a559cd9702ad296603a8a58955f2abc67d8c43049e3372557caaf048e094c61f4aaf9876092c66b4aa3850a08f2550c93d13192a6e0cd824092c70c24189896295332e6c0908113175d29661c0802c948b0c5c82a4a2f866e0cd44754a2d852e0d72510c2b704d9286619a832886e70adc1338373142b0a3c1214a0f8ae208d2505c42f1cfd108e21183ac940b045465d49ad935a256a4edca8d0692292a4e2c3b517f126364c685d893870cdc19e8a5893770dfc4af49ad96da08c4546499b8b06169411e495f859a0b3c016494585a6257a49ec09f014216e249cc945127a135449c498d883610da4afc2d500591e9e56f83d1165910a63d687a709aa1e8a200c40108512576267802d01d2116a4a5c94b09362c0a4abc95d12ae3e1a4aecacb062e263a4abc3111f81252e58b8495169924961b08363198d233e1878884914322841828319111922865028309114122f618e8a0684132f8c106820903f62f42457c4d11c9d01fe03f81568ecb17cc592444d9ff61d921aac355015910a64928aa28803127c4a542d785ae129c30884cb05ae120445e818309fe10a426988cf115e2c5c6a28b3d080211040ab8e530256036c22644298c22132c2408183085213fa45ec2d1117925568148aa48983127426048e5893a2392492c487155d22f645e84a705ad123e24d848f1249252e2478a98917b0b2c45e902c926b0fdc30b48bd8c22132c30b82d7090222f4308813505ae245624e849115ed23c627284fe89831244579444d8982113435648e589222bd234bc931090e24da16bc6110d2e060c7f382d7059622ee18b8f8e85af1a5c30884cb05ae185c45d88e50b26060c50a48e58c22060c7f38611119e12bc7fb48bb8c22132c16b86970c2e0b2c45d85930c22060c2658a14917722ec467c6110996185c45ec3ff08b122ee30884af13c522ce084847c8e73140c3be46978e721a5c1658fc091570c5c4b94739862e1a5e165873905a21a5a454c4cb0c2d21164a781ad13ad1ce630882d7095e0b2c7c346978c0640b21f8c22b0e120892198c53f16c90b5e16882cb07e20b5c7a28331071a25547df43f185ae0b2c1688739108a3ee482888a907e20d04180869714210fc622085030c1217b44b283f1134122a680d8341035a0c047d08a0a908b0b2c1688fa68e730b4416582d71f4e3ee42f687391f6e11047e789e08e7328c418089c887e317dc64243319ef2270a17ecac90622278217dc30d14050b5e30882cb05a20b5c17d90510662060c1f889e30e72291417e8e6f119d1ce60c18739071a252c3b7c1ad12b51ce651782fd1cde22f21f8c6110306132c4988b1115aa26c40d6850315f60f441c58f9d07e2036c7e84331a0a20b44165898d108a0cc4563876f0e72256a3b7c93b14322b6a198c98d06611ce60d6894b071e283a17dc2d705f50cc64cf89db11d21a5c4e342fb85962c5c17d833112a640fc59b433185f62cf4220838d1f9e252c0d6895685f7276c4ef8fe3138d0b5e308813505f6184426586170b260b2c16b8739030640bc1988e3306e51ce617d86110996185c2c9873905a218042b1900a8e730bec30884cb0c2e164c16882cb1d6a1ce40c18e6f115622a44ee84410a061dba39cc2cb05f63ad439c899b137626b44728f188e730bec1658eb505a2140c39c893508821dbe2f689a1137e25941c7876e8e730bec16882cb116624d217dc611026a184416b88f105f60b441658739122a) (ReplayFast.packedGroup 6 0x192460c86d1082e13f42ad84370bfa3c2a030cc17000e30842dd83bf183a13f46a881b0800f019c60c800700c23052033c0bf00ce303c10c8ea10032017a033c0bf00ce308c78e80191ac1019e78d8067182a088460982e9016e002c60340b7817e18946068f1b03d6019c60a8f27082e19143578e1d1ac2006426d406189e6303c0308f1a800f1194611803d181e106c003403d817e00f402f8219184202dc3288c18807b00f413c821903a6308213cc0170526079413c8c210a5614a460c8465184509e601e81d3982e02dc0d8c3b5183102de02980bf17b60a4c6fd4067882e001a000c001182a0dac6e7400180ce30640008d6308c600646a340679daa194461040019daa30840318c0d040a030400080670c66085430d80b7181d03361e183ad06fe305a005c00b019704645c0400b82d202fc6b08019001619b40e9400b8c5e00042318d46800301640668c4b1812045c08c80cb0002002c6058b811c1a02fc3848067181a07ac0d8866d0c7a374c05b8c0f043208546108c130a1a06bc1238c11082e3d020d8c1191702045c60580bf00ce07ac3848c0d02d2074c60982150442303c610827f0a1a06c4187834d0646365a0e9c275039b0d841a741cb884a02fc082c05300e63cea030c0bf0c4a30340f58f271ba619643208dcb0442304c1b0827f0326119461180611822014c816406188ca02fc3128c0d0a722dd45bb82471bb60a7c1928b7a800f02fc029800718321194611829700c1001e02980bf1d4e30443128c0d1e3608846098279032607ac0e58007039a19046e58ea50ade04146bb8c22820b0a5c78e8425004a02b2026cbdb0a3e147460c8dc11845001e17380bf181e0bb470d8c06800b05a402682ef000a18a46db8dd30016074a002c005000e04125dac06b032e2ed46e28c0d03d607d43898b809e2b046c5c04ef7980e0bdc60a4ea38212301a33ec46308d219f2750c52b1d460eb26f8c053018202b26a5c3bb09e2307213dc06b04f618a2239c56f1fbd057e1398279182637c4608415d82be05746038c0908e6003233ec10d180d13ce2328c23017e0a5429482191d4111962798465182513ce1108f1a88cb352c05f8f15182e119401d8c0d03da303c10c806683db07b477b85210cfa186c656446588c611942798c0688cb11a423290958832307a279c10b002a352a232c46308ca11a460e84f3183d194670690928b3b15c475286510ce61672849c3b5182d3c260358f0883ef07dc0f681f5184230340328b808c7f18fc0e84fe587ea3f92848c1ed048e1b0a7c4c3f5182d35de2b88d7718350f8e20e80590b7a14740fb82731d4e30440cb8dc71ae619241238673181a166c2b783e307ea305c1e187091701369e02c852718422f6c7c48da6a10f04646034f898b52357279ec02902113bde290837908220e8226dc46308ee3cf460f843b082605b426d4df59bea11fa74bcef706663a5a77bcf89131d325e19d833514992ae655c830f139d2a5664b8317061e2a5264bc97b063a267a647c58f0566421a541cac515060d245214c2b947e2afc1a48a7c9243248447c834912192f066158bc10232323a615c1291ded309e613824f048e30aa613cc270496325a847d08f0fce038c3f0508f81be038446e452d8a5a3aca645c1250232322a75fcebf1d7a09aa2cec27d0b3905ee19f817a99ab16842984bd997b233541068bc697b3080c1028bd8907713ec38648039076038c4014efb81c603844054c4d943e299c1a48aa494d329a45158349156118c63188efb18993b3e0608f148ea303c471647458146026c114908f04551d063a28751066e1d02716c4cf201932e67168cb91869385603a80731c29112622080e1089139b603780731d9d1d1619a83410e8938b603780731c5932e60098023197207123a9c31d062e1d4a5edc7bb0a9e2f6a0a9ce6d1b21051e165878f0f56182c04d806f00e21e4c0c78ac70666054c26780db0f3e17bc0a34d7580de01cc6ba508f83720b12846c24f0496319a2aac58b0aa920e62f688389da716446a24cbd85961c7c0884c5d80ea01cc2c24c3783b608aa61ac06f00e63b4a3adc75b18b12e2e61a8cbd027a31725c4c13d186d2e1e5c4908d170e091c5c5508d8496093c5e5450d981a143460b4ee7814a028c03a80731dcd2f6e79987d09793076c2994b8997122f241298bda9fab3f543bf508b8a9e4152844c0bb0115421e0dc8266a10b14dc6b3857ca0f741ec4d850838396088a69fcd3f0a2542060ed8564a0ff14dc2b24e35884a38d283ecedf02213cfe69f8f3ea0f70e3c4cf50798a6e15a21fcc3f9017a105421c5077830613fa6d5cdab0a1d41d62808ed0a0e721040718808a0e316a4756506f8ada14c2836c4cd1c1141ae2cb85bea0d314dc1789064a0cf11c46b3506585260d42831c0d3005941862f68d689cf739ec7a64e05802e3812291c5430a45417e30a8156a0bb185413450559f56126c7ea50479dba131c2549045808e116225fc443097d40fe267845ea05f16842be502985d240a2816c07305223ab2618c141026e30c2814c27f03a1408e14981e2a0370a4412143b1882e0ec2809c1db0449317e2b1860698b7031c27f48d1981e316c09c8c5e8aaf155c463854b11a1155e2ab855116b5402e3db874d035a1d8a803c117024a049c5d75005804a0e5a801c1a30479)))) (q (q (ReplayFast.packedGroup 6 0x37e420a8c1f0126306a06ac03d009e05740558de3184100be01e804f183205740558c2101aa00bc161815f8ba6185a017c0011702185c130802e81ab306401e804f02ba101c05580a9014a308408285d71bf2105461182c3183e306c1228093181e057c6068233182215c4361409386fa00045c08093074219dc33d8dcb0cde03540b2908681ab36b406a819082cb09ec30d82f705063052049c4690125057e1228cad032619046e582750c2e096c608415d815602a40528c2103d6087410b8c0d181e04146118cad0c9219fc6fc8415183e306c0288eb7012707f4603404f807a013c607809318321484066c1051845024e01e8c210a32175c20b83b1087604d42b2406180b202b401283ac809f146401e8c21042e37da01ec00117022f6c01e804f181e015c1da84171832146c0d7404f807a2f6c28e851f184630641458da4807b00f40008b8100b2156a01ec001170208340278c2317b614e40008093007a303c29a80611bde02b46088165051201ac6e38c151ba600045c083c3078a305c60e8e0f00ce393460f403d819a00f460c40cd850e2f6c366409583420792049c001170201842ad8001019a2e02030cbdb00022e0405583bd0d9a3062027cbdb064900f603080018e0200f46108bdb0002302c02981eb02ba304c10d8215181a303c027809501260c94611851d195a1914337815f0d9a0a2460a82e906c60d3a0afc1eb02ba304c10d8c0d042a303c01e8c2117b6014c02783251846147465686450cde024c04a80c10002302c003815f1bde37c46088289182a0ba41b181670af60d320afcc1903d60574609821b181a0854607803d18422f6c02983251846147465686490cfe001c20a84191836307c75b805108c613ca027c15d18260854607805302be00f46108bdb02ba304c029804f035f0c94611404f807a30845ed815d182606bc6f88407042a303c027821b181a07ac0008c0b0a3a32b46e981cf0c52058c84a41cf9842303c28e859500da1f0c60d841d0a6906be0ae8c13042a303c0f5803d18420004605826f05160a241428c23182a304428e81611e12019c14f415d81861c2401e8c2103da308c2de8bdb00a6030c0d78417015a09bc05a829903d600046058c0d039e303c7a0829303b20db4608826506d20574035824705421d1c6cf85991231073e01e8c210b7a09bc05a8001181614740c981cf1ae6374c123865918221b841478c1483db00f46108bdb00a6030c0d78417015a0a6414a8dff044906be60c803d18423804849403d807a14e4239846300ca04146068c23035e307423a8ed50e02380460c8c130432305c0f68c0e835f00040d7415d8002302c0b18c1f02ba0a7a239c00702150a7e0938c1c84f705ac0b68ef683970eec1e081ca84b3354c60b41058c76308408281b1818e030c0058b80820b304c2e5841b020a307412c827b015a01cc60881b1181e14a42db427b80a6015478a41b183e6307412c85cb083609ec0d88369053e302a13dcdc70a3216da0d8c1f304e602d40d84259816a09bc14b8291052a30546088c0f05d20d840f98df30363374c32c829d048e30340328278820b172c20d843b0872304c05a84f109fa307c605825902c60da42398c0f009e07cc08285190362189414b8291182a3044174870304f518962d98625015906c60298055036111ce60980b500ae0a5429487a91e82084c2d981eb08e5041605a8bb5024a30440828b808c7730842e5841b01923b545c08633887604a460e84fd001518be21c84c90875189677684af0ac9186e17385d7042e0bdc7b28c1506be0d3a0fec0071c4105965c0855b170202d46098287181e07f41458c230a3a0a146088dc70c8a19bc1448c15210e001c085810908ee0b9c60f81650de615ee191850c8ab70ef460c42c185120dac160450d9b2e3022279c10b180d0c96064832489b715ec80d41f78a4207dc004ce5b00120e82232cc151d4e30421f1c2ed181d001e00380d7180d0efe60581151701001e08c800682bf0a04611841b02bd0ed66f580c5001508ce1428232864b0a2c6eb429f800209e60948b80832330440c8827584fa283a003c007170109662078c190826102c6118c1b07063c72119c2590dd108162e7843a83a7068c12140b5816a02cc60580011701072e60b8d531831032e603803d019506c60658c06835f049c60540b7898e117a033c4110826103460c8c1f20ce306a026c05917b602b4753826f05260a246088c0f1826065c02681cf016619243398e170ae20f8c60d4061877a2e0201ec007180d00be1018c0c8017049460540078002045c60540019c1a305c00080b71831000600081eb000e308405f82050e263032000c0010016380c609400b817e001c6108bdb0002002c0178c23007a30542de84171e360d840008211181a00f460a8275000e30845ed80bf00a602b47a081d718223944123819518120a7c3268232805f0a5471a400b980e3c6c000803d182a085460982eb001500060038c21017e303c78d81eb00c2019c60e8e0d036230640e58d630e12304400c802f181a14340cb8e3f1fe2146423a8dc7180e190431d81af048e304c17680008363383460b80b7800e0ed46104067800e308470683bf182d018670680071842305c03083bf183901866118061182e001c6108c0f0a3a3c6c0f580bf1b7e30342868cad076a) (q (ReplayFast.packedGroup 6 0x153c1c587588343133441984c7109621241e884810362068442b41b1899a20cc42483d1109a06be2a7838b0a061d620d0c4ab1ce6211a0ccc0ab05160a1425e41978b0e162c162419383f62f620bacf2502ea153c2a28b4e82eb3c940ba8b5a83232f640fc81ef179d05d6792833082db00ac11e82410522314a0b5c4971b1d05a601380150385059e12b851082c7163469d41618b4a388a0aec3931a6d05462f085dd1ce104f61d3852e825f00ec0e3411b8b2209b208ac029003203d2082c10501c2038c4034105907e037c4d7410181c2038c3fe4007800e311461e8247188103fe26a8b2881ab0b4457e40cd819a324408c8bc2819b049408b8bb08197085c1b740b58b1e164421c40998b0e15f204bc0c91ab5024e8038bc080db0d0c0d6832d0462095409e82e080cf0e1c7554051899e403a027c4b908b501361578374809705d414d8cc5199215c4661403d805a0e4481f402f85ca034c01f81510116133407b400b953204740948b8c80130a5c0564007800e33f41278cde800f094c1258cd8800b16242be4001836200f40048c1900b200bc0058c0f04e600045c081f5016a105c002810517b602b41488c11000e3c2428c83c304b1001e00280091832016420b810517b602b414b8066800b002460c841700b200045c0802f0016303c0fa804b00ce3a9c60880050d12374c0288df2800b002460c8417000e14641d683770762001460d8c2300b2012c0338ea7182215c40268c21007a0f541f584391c2617440278c1f02c63554605404f88ee13d45c74007800a306c61180091832105c02c804b00ce3a9c60885710016303c0cb803d005e09cc0008b8103ea001c6e386410c92372c3438673046e166c19185bb08720fac1eb812f0a19012e0028c1b00da002460c8417007a0164017800b181e09cc0008b8103ea02d40258f0901261192025c02f0016303c13980b5000a306c03680011702012c01e862d0d1a308c31386550012306420b81f50a320eb41d881cb06ee307423a8c07022a013c6054093807a00bc0058c0f04e600045c081f5016a001c04c82e705de3a8a026c0051836308c0048c19082e00f4017800b181e09cc0008b8103ea02d402585bd0a3a01343588067982a105c0b4816d02c2301c60f8c0b08ee13d4271400580123064742851900ce30540048c191ace00f401780b50016303c1398463000a301c23a8c1d000209e2033c00918320e0c20b803d00b200045c0802f0016303c05a8ea71822351c742851902ce2ed460b83c1183a11d48338c0702d6307a01ec001170200f408d803d180e101c0048c1900b200045c080671846024c60f840b183636ec74281150b52379c605409380ce308c01e8c07001230640008471077e369c759403d801230640008b81000e042c23a8477183a307c2098c23078a0412004c007007a025c004403d800e00f41738ea3007a002c1f1405185ce001c07f8ea2807b01440008b81005e002c607827303ea00f41de810518460edc60b81d10c9219cc0498647183610547f280d50ade38e2049c00708c604042794051800e00260658e21001100f6290805080130024204840f183600f460f4009805e002c607827300022e040fa80b5001207dc028c51f019900f620c800117020edc6a58f89086d002e005828d18220a54611802f016a00045c0803d1842082c2de8051181a0a842b7857118363f940494051807a014461040938786305a028c19900022e0400580a300ae001c1e18c17009200b41bf855a807b002c1468c110526305414a8c23005e00045c0803d183214ac7428c1b0ae201441098e9305ea421a028cc11016a00045c08c0d04020d84325403d82ba00f46a48c1a807b002c1498c15051a304414a8c23005e02d414c8571007a07ac10983611fbd00f6005828d18220a54611857102ba01442088293182a02ac01780b5053200f40c88c0d1fbe16741b285bb012506460cc80491e963a4a0aec00102ba2e02028c00b052a0a341498c1504de02ac0178001170207640f081dd00a2306c0ae816781aa2b6c7f2405198461044608806b053200045c083cf0ae2161401e888b076e305c0288c0d04ca091c4374051816a00045c0804b009207140e182cb048a22441b0834b1b4100f600082071701002e02b802f00022e046dd8c1b007a3064103800a807b015c20b80ad004a2f6c610852b1c81002e02b802f079e002c60f84191e8202b46088bdb020a308c2b8803d083200045c08d4b087500f65ed81051842304405a85bb0ba20a842c08c0d04261cca005c02f00022e0400383bd0776041460e8c23007a09dc1be840900da02d40008b810096001c314862b0cf2190c00580510742301c33e82f705ce073460a400b84ee02d403680011702012c316868d0c4e1954005804f84ee13f46e7835f054616ec2cb843507d60f5201ec27b02d63a8a017cc13005e00f461080011702175c20b8632805f00f461080011702306401785d7009e002a0b2c4390c5e357a0aec3b7182d03561fa84388127302c027c00117020eec21d84fd183900be60c804f007a3084055815d005e37a402780011702024c607800b06be02ac05480a500022e041b58c1503f209fc17490290c8a19bc6fc8c1f02da0d3a049c0d50c2a00f4027815d1d7e00f4610852918460354122804f02ba101c05580a9014a) (ReplayFast.packedGroup 6 0x133c230457b9a46346c2b88d04826f04dc3ad45779e8e099a2b9c54b151105065aa8b570a962daa09bcb8b028204dc617455b931227322abc0bf06e914862ab854f1e461564462451f80c63ac41ba42118422356218dc2cb06b50c2e2f685ef1611064e2fa819286070c0c51e8889063627f2181c30b118e0c0c55e430b86160c1c44d451d939607d453b451b86720cd440445118c1a2a32286c11902262e5a279cc5102422ea2276c1b905c913ae3518b4689d32b3c1c68ae087cb0f9441444d99ee6398480c44d780a600e483144c5866a1f8a261c361097f2214244c1a9035623aa23ec00118e2092c63b447788ee121c24f8a2888ef284c2498a1c88e742340004471862e23aa237c0c9087511ae1c78f9b1dd50f1e2418d7b0eae0f1a232c53f0a023cc2221c4890886135476d441d8c1618344b5419d833a0712209c5eb20910c8e2a783228823004c802440f80de0992205cefb1086037c4d94409836606ec01643e587ca20c2203cd4d08f50fd683980e101be26c21f2c349102d0f8e1f283e287df0fbc44f831313150fbe18c830f11010fb610b8f4704c90f9618c830f10f90f8e4c2831311350f867bd8abd061e274a1ebcf53066a0d0c41243d386860ce44b443d183463d1c80d8530878b207c3ff881f067225b21e1c3350c390f060638e0a853f073414f4003899e000a138c0b104e10efe2c385a284ff131c13f4205819208121dec4cd20b50eee15b8fbe876b108477e43a18bfa1d921bec58f144101960a5806486e7161c81743658b1e0dca1b1c58713350a06140864684931824124436185b23ec21a7c75318750d3625388e48697153c46140b981723952198c0451b110cb61c784971cf50c8e2f5870b1b1e1a442ef877c85eb128427486b50d6e1b0437c8f7f0ef90bbe36085eb0efa178c30e42a39f0634c2150c58f1c8d0a7e769861085370ae45b2428d8be614f46c742859e620e2c81d42838bde39c213fc4af08b509ee1198f5a84f338ac73a42758b22391a137c4270b69096e2f78eb884b304541cb425781c2188212ac4cb20ed094e19f870a848f0e5463f42378bda14fc2808d691e6108ce7ba850e84370d14385421598b610e2106c5111dc207d2105cb6916de165c5b64205883608120fec5830afa0a442db41fb894612742488af083ef133422c417188aa05c20a9c153184e30a2067c47d019e22ca0fac33505c107b611181e1852607a20eecd910c6a13aa0e7c4af0c0d07362c48d4483971834377419389163f4a0c8c193032106c61c6838b15a506be07784551ffd068624484d51b1905ee0bd87e506661f8a0bdc33d066e20620bcc059137504fe2f78e7c827304e409f88a682e3011c7c0839882a701dc6138c9504a6327a0a1c017004e03da09fc389114904e61c688a4817b200c07080df1355023e05c808e80f710541f0407988160f4a035c70b0bc6143a034c33902a5019605c803f0115000e266800300d201ac03c806507a22cf42558b1a80cb133400181a1098e120403280bd00f60f945a68177086a39bc78f8701177d02f65a681771fda062c565817b07ca2df2032c4cd00d606847f68453098e12042558b1f02ee019416480bd137d0196515806505fe26fa032c2e5059e1804086806500f618c203ccaed09562b62035c1a108a61334263848108c6137c0358add15be110c26a817700f228446bf86a50d6e13aa03ccadf02ee0b244d080df00f6318a035c06908c606847f684cd098e120403584b900f204e45188309117e04ee7d2843482732cb40bb82c9139202f62f883430e0d01ee6b7883a80f33fb41e8844300f213545a28509073e17e403d84c5025a29e41688a35020611bc35382cb0bd217c44e6407b8bf20e7c28486ad0d061af42918b4b1f4a230402e8547079501e622184bf0d5a1aac35286b508d62d140bb84ec80d701a40d084cd098e118c24084b900d61e9c5a0838b07da140c34986911e663cc2035c17700d62cc4281838b1e6a22fc02e8551079a3e0c287406b87a21354699406980060684263848116922ce45b684ab164e05dc26a844309da1ad435b86ab0d4a37746bf812d00d6291a001c1a11fda131c0018b490bd605dc03486b5061a291c1688d0b150d01ae1688a8680d31204277400380061334034830d062e01ac508406987a201a2001c003034101a618b89c9061a0b2451840039fda000c266845309022b942a780691b1e0d0c19c89a105962972034c5f7142201a41a1806b85922682034c5eb1f2a069418b82e51341000e7f68069000606bc5984069898e01a41f6838b168101a62f586950dda0d0c19c89cd059629e2001c5eb1fda13342638615090205ec09d85390aa615142ac80030a9e179c0e58abf16ba2d4c4648e790576169c4c683e502ee20ec05e8c38800704ec2a285530bd606c403483ef0d1e1a5436986b90dda15cc2bb84ef068a0ce47e3827d00d605c40bc800280d301a403d8079027e1c1c3768e7702e204e436c84c30ae6135c13e859f0ce61ee4316413f80d2050c19c813f09de130c35a84d909ae1b542b9857704fa000e2cf86db0ce6372c31680031bb504ee2f5813b07de072c2f085ff1b1e1bfc0a18f6c8397072c38381391ff9072e0a1813f09de1acc69c413b8bd61a4c34786950df21aa435c86ed0bfe13bc09d85e11a7106860d088528363))) (q (ReplayFast.packedGroup 6 0x1b2629c82bb202630dc35ecdbf1cdd1ae62a78f7a8aa7153c2a98b5c8d6f03ac016425b887e096a359c2b906d91ac60c286af85720dd212bc49f04ad119e26884668d5b39e42c6870c8d57168473c46a99b3a0622353c4a901f91a961a28f188d2b07641ae4693855e3f047c2427983063b5c13c82548b5b16ac2d680ac8347068c120468f8bda3b42236c12d08d91a360d681f48d0f0ae415480ac8d0704640898b9e8cff02840c34153970e04640a9467d9b2e056233dcc03023232ea33cc2c704c919de1148e25044919ce1148ecf04490cc6840822c802300441984409802210221e0c011078109e600882788557004415541af802206ba337c0111b05058600881608cdb00446dd466980223e3a192c011064900260088008807b004401e4661802241c232ac0111d5919360088f788c93004452c464780222b5a1aac01106a9190e008895c8c7700444af4431802210c231ac01112890af600882bc8c5f0044821462d80223a9a310c0111cb1060600881808bf7004472b453d80223602056c011015900b6008802c814f1dfc76c8387034a029a16bcd5f039a0b5a291c4b30c0512860d6820c88cf00440438e99115e36e40ac44298a920e3c214832a88c70e3c19684298bbe1784273850e86573ef47a642eb868e3d5a0efc49f04b5035e09684490cd20caa054c591010e09aa053c8af023603247c9409d83720abc172822d1b7a0dd202bc39103ed014e0ef8530803b2ef408f811717323d0c5d5401b81ae042a008c011014e015c00e846700360b241728603059612bc71486551bc239d200dc46700ae006c0088603095e03ec77c84fd08cd007e1ae8370803b015c00e8467026a1e8a00ec0570c06007402b84af1de90076233805700a60b241758429003a007c392805d0c99007621480a9013a004400e8165038510a602b80a70c02180c10e805589fa0dd2029c46300aa014c00d8011085203ec77c84fd0015119e7788056889b142429142eb80ae1204301405997660494649405780ae0bac0538e7500b2133c30b81830f9e128431082af057602a404e801b002210e46e18ff70b12055c31e8d9706a60b5c7e242eb894202a40538621057611ba02cc4a1014e188415d80a908de015c3e780a70306006c0088ef901f60b2477f862d061a1db202bc621014e015c25082bb01520154029801b0022016407b82eb012612a423742eb80ae006c008805901ee02740c484a9098e03f45c2861680b3027402a805300163be46d18eee80af0bac02a8057014e1284008801b00b203d477c836b05f21132175c0110036016407a875f0942029c02b80551df20dac17c8ff880b3128405386210576016402b805508ce0b24172821d0a6614f43e487a10f0a1ed477c81030c860dac1758cae8a7b128431080a708ce0b9410e805700b214cc0d282c9057614f477c836b0bf60bac3c087770ef63cfc33745fb80a62fa40908c7c88cf0b2423345e98232045c5e2446788ce0c343b884930942029c31082bb0f0217a414c85531ee23a0437e44678036004407b8621014e1284157805900ae01543a5871b0f421e141a281030cc21244263861708ce0dac2fd862f05d2326c3248c988c5f17ec02a863b0c9232aa2fdc05700aa014c31a8ba688cf029c2fd81030942188415d80a9013a016402a805301261154323862f087213c4092874f019a2eb45b98b710f8a1ed42338d428c8b0dac17c46218c8a1cdc336830d05921c922a0c5dd0bca188229ec0a7057614f433985410a7b14f42a487be8ce7029c15d87b28cdb191433687368943029c02a805309420dd427e86730caa002a339c4a1014e0dd427e8d5509f62e1422c466f861a39a43b844a19dea1eb4337901d0a72029c054809d09421ed43ce843b092a39bc3ba816f1e1d128680e87ad0a72029c054809d087639bc2af816f094213bc35b86f90d6a1a6c3c585ff0f621e6c2f08fc28cdf029c32287370cde1eb47798afb094238bc1ba87290e5a05bc22084ef0d6a1a6c7e1872e8cdf191439b866f014e34b46aa83748cdf029c02c805306ea355427e8b85094e2712336c3170e41198604e805500a610a407881890c511956053801b0022372407b463585d218d2322c31f0c8a0c4c164875e839710fc0e5464586121912329cde106e119461b580928c8b0c7c3c2401f826a19140b183090e56124439382e71dd2015400f8011072e1cbc1c58647196519360b187690c8a029c029801f002200743bb839703860e2c7838e6509f22fc2325c2310dad19261db8b850c8f13f4316427b871a140413d4645814e027402b82bb0ac60fc22ccc0f10b3115062a087b08c87152429d87c08237021c08d463d81e240fa053c0a70c791906280843f0bf20e346d5463b80b2015c02a863a8c7b1e2418287948c7733b4654463580ae01540298bd305da2ea2053c0a700ae015417c82d106b518ce0f98bca8c5f016402a805317460edc646462d80aa014c315cc8b1756045c5de42eb80ae015417582e9193918a625c80928c4f140429d850e80ff05fc03f46258fd223841a2880080db1afc3648dd10ca61984036461b8fda0d0c47345e98bea17dc3b845bd8c2a167a2a3c5bd0a8e15445a845bd918e14fc46545bb8416348a2d4c533154e14ba2d1c21320fd167e2be85830522400a2cec28f03a5166e055835c8b33) (q (ReplayFast.packedGroup 6 0x72c0bd8d87044e0c0416487950bee17fc37b87750e25089e1138911066e2932113c33d066623f2053c5fd0656123c4a582c9063a3fbc18e848f067e0cac16582c90372077c1808227014e1bdc2ff85e10bee154c7da8d791401029e18086c10eea0fb439c80a7151d123e2ba833f8596077c164833e8657129c0e582cb06560b2418e8fef0602077c164848f0eea1ee2247c6f70bfe17dc503432b85923b7407984a9019e03f41d383970b2239b40bc41cb83be0c0419582cb02f6100416481cb0902123c30cc0f11e190cfe19f830d07e7279419c880e867f0cfc199830d1019072e38983f30bfe1bd437b879502f6183c2f58fd50a060e1c31e881103960cdc5268619149d072e2f58fb31226072c47d481182f60fcc7ea83870c7a140c2ff86f50f2a183c2f5833d06663ecc47f8619887e1862200c40112360cdc52a4401867a0ccc48343f38bea17dc804833313d50fb65318333153d0cae16582c907da10040428f9103be0c041f987b906562a5c199830713cd1ee65528333060e27a233ac5ff0dee1b047ea87750e72104c1998a8e87db0fb42bac1b91cc50fce55f833314f90fb61648f910596077c18087b907e60fb482a882a87db0b2c0dc82270cc20fb21f9c3f30ae9089e2af822687db129c1f643f3867e0ccc41143ed86020b247c881df0bfe1bdc36082cb105e06e43dc881907da204454943ed860217fc37e861f0dee19d41c585bf17220fcc2ca839d00ee14dc1f6852e90331ee439c8813952e204619f83331035200e0ec82a504451ffe1c6838b1412040c566471f837213b4157826b0e3e022c1ca87ff1c5109ae01f803907da088a045c2af09da06e473180f30c720fb46d8808a84af095c31d40858b2206e427682cd100e38a4042826d100609aa403c0a90236200e15282428caf06e432b8f470c711ffe27681b90f4603b431c855f07da14ac1fc83848c7306e411186671ac218e404f81d28ffb0e147b585368fe7006471442278b1e0acc11387ed8cce09b23bbc1b90eee18e23f4c22d07a200dc31c47e5877a1e8a3f0c2cb0ed33eb415d855f0ed11e6e1c68a08880317f42004413871a0e2c52d406780ce18f218dc0a30635077e16481de84af0e9c29b41df83be0b2c7c8830115de129c6c741df83be104c1658aef0602129c12b44139b0e12a476e904701fa033c209817901363b240c38d610125104e65e817884af363c2f085f71f96287c7e48a3e83bf104c2fe84bb1296077c3cd8cbd0fc1077e18081df0bba17943048af904ae214a209c4a705960c042f58aef1b1e17dc7e589f3147e28d420983871f0e18f440b47e38d6e18bc17247e18f461f661d387a088ef0b3435b815d0c75077e6c785e10bee287c0ef88168803100418384768f9f17ac38586910c3a1bdc2ff85df0bc217dc3e78fb51dd639c407088108f9f17dc2f08a1703be204a181c3030fb20d1442e47c9a02a0d0419d885e8f8b0abc116448f8bfa123c19e84008f731ee4410833f14a11f0e3e18f8b13151f0e199833b12e91f061378fe08f7f184439b47b18b221ec23dcc333067220b23dacb1314ce2a9469389328083010412fc25f1d391ece7dd8f288f6306e415782cb07a2099a3c4c7890fc20cdc3f947ad9f76024a2bbcf470455089e2bb82268e53163c39483ba8e031c0419e833312091dee4688c31171232fa389c77b0e2515162f985448f531ea41a183410fa51ea63ea834510b11e9e5178e948f471e740de863a8f430b3c459479d85ca03b431d479b861a22f23acc75912de0cdc470466f813e02840bf835d0cdd1e563ca833d066623b23cac9e5066e23ba3c4c3450672235a3c2c609148d1e0664781b905663e822a2c5f50bee2892180c5450a9e0c0418a830d146d1df639482668ee33b7408a86c88cc316447174553861a30ca180c553060219823b6c31d15e51d4e48b8abb04622942330c6610a9e1db2330c6610ee22f8c3a947718cc20c5429c86110ea60aec3b48fac8cc32f6c29c86610ea60aec73781850eca1ab621680ac8cc32f6c29c87531cde35bc33086ac8e6f1cdc199833d12111cde48e833714ad186e30d8737068a201a2acc5e5088d0c461a283410fe50c0e19c83370fa50c062a78727062a17f429c831106060c02188c3150a7215644fe83110ee225823bdc333067a240a3bbc66704590c0e181877185960f44647430186023ea22acc3150ab222223b6c315061a1d7a3b4c35d0ecb027c0ec83f08ebf0c744fe475b861a28ea3acc3350682240a3a9c31f061a0c542a788888e97075c1f847479cfe417a020c041008a056a39bc2d90682186a399c2af1b911cbe18b88808e5b335c7fa472b8c1a299a242c485106d1ca67cf82688e4f39945ed85390e4b3d3c1e08f488e433af41b7442b886610ac056471b862e261a389c917066e2942381c33306760b244b8470192320cdc52946d3862226e20bdc17b0da60ce41a288fa8de700ac2c0c01903850c5618a854f0b01023618b89d8802b005404646e98db23202370c31710fd16062a28b52847f08fc2c046d78dae0d0419a885c8db72b6c2d08cd51e9e350236cc3170ab51b5e43a833710b11ae61b08884862b1ae4164854f11920c544ea46d58666259a35bc0f30d6d1b4e19f817a8d93411c36446d1a08a116a2ecc6150bb11b261cb80fc8d73154c36482c90d71) (ReplayFast.packedGroup 6 0x16043038141106116062b685758c06070e25b86010966159c40d81c305ca38a400c82cb0592208c2c041c3896e18042ba82c900f212cc2b382cd0386006441b837106de06141618e3701563d6241bc2cb145a16022bac4b70c0215d440d84b28aeb0b2c25984fd0ace0b2403c81bf064a18c407b8029145a15d203ccd711b360dba019c0330bfa0c0425b834d00f220dc192883f8d12087c6df883b99a2045c65d48378eae01e241ac3b1138920ce60185f7021e2814668407980f200cc2fe834d096e0c04418c3250cf50ede67983b719e9209604f818880f301e401943b38b2e170203cc5fd0aca077c2b64033806601e41d982e51c5212dc1a68019008e00e41d546958a6214cc1d285b487670ecc1f4cdbf1d990ece0198325069a12dc03c800b008a03dc01483990757351c4e2432585920fb216cc41708dd01e603c82e51c5200e400c82c90066209465e82cb0aca0b64111869506dd0b662b28131842e0c946a3853680f320940f5803306be0b6410e81bd0426087c0dc82cb096e0d3454d882d05920fb41d9818502620dbc516800b0b3603dc01483990756357421c83e907d60dec03c43b3896e0eca416c4b705920fb404943b38592043c1d9482985ca00e46de8fd100bd2096019856c876717dc049403387661d5c30083b30066159a410c207040607e466947b18f620152019c0330c0612cc410881b10470b2c1648a2c90430b9471480190592180c25982cb0766206c2c0d0650ae900ce019860300aa12ca2bac59b1eb100ce019860309660ecc2c0857506e2031427c8e3704c2185a40fc2e30c6115d61b582e30ae9160630184b30b02206e27e83708b030a2440d881f0586028416685811eb1207e1b5881f0aeb15d4318481f837e38a240dc2c91b3500ce1d98566806300cc0188000903308ac0f0836e901b087c344c2e50ccb00e471443b39032180a1bdc11917da32da03cc80d00f21a24332832106f22ebc1d98bac86f304741768bd680f30dec1d9837917722ffc03c8c0086f72fdc5fd8bb706f601e240cc523059613f41b8837505522046164835c901b2f745fa857117dd07b60f6836e8fd7011c02482e48fd3150c2a58b528fcb34945fe47b9892222da3d8c0c91c911e565b787858a962d7a3bfc7091ac203cc17247778946124458e4769886a3b1c3afc1f708ef0e4423b47579a9e35641724149815602846b781488e7335c46d68c8705c903fe07f8b4a8e3f0b2416586a907e51bf62f68f868deb2a044a640e180ba0382118ca61046224a2377c38d1f361e0a375c23112611b3e23786759ede0dd207fc0ff1675195e37585c48ca7249c57f864b14bd19362cd843a8c730e3481a8f5a8bf3022c2b645f79ade3dba2a2c55305c9136657787071691125e2f786ed0d8a0e3428785e71d8909ae15784ed059606e41358e2887e7194c1ba43c790a62a1c31b8b38866714ec196c50108d503861c480e1079a1d5c227430787120e7c1e3416b8be617d4555415182a2363a035c6f70df21b04035404f894e013a033c0671cc5013e18e830d009e0c7c44340a9897622ca053c34303561f6a027c30d1ca60c3402788ab063a029c304830113fe17cc6c782cb07e5013e186804f115602a418e8d8713ee029c4ff85f3211627f2054c8ab014e18241868301060e02a43088795063a27ec4fb89ff0be605aa054c333060e0c3445580a7060206e418e8a0313fe17cc26c832d045e02a2199c30d066618443ca88ab014e182418e89ff051a27f2199c307061a22ac0538609060206e4159811b20420b2c3af86751b1d0cb64fd89f713fa0cb44fa430786020c3445580a70c7a0e1c3af90211fa9072e586846515a1013e027830d1ca5013e19983011156072c2a285ff0dfa1b3c37b86c10df20c1c02786090bd6125c2ed8fb51f563f5c47944978a8a125c8458fb48bb706e42cec58f0566176a19ec28703d10c1e1838333a012013c18085ff0dee402430485eb1156072c18689f713f227fc21f85090ddd013e455830d0b3a0ccc2a283010bfe1bf436786f70d8217f42f580f1207e0e1c3c28a470efe27f424b804f11e60cf430e45db84ce09b469a8fc0809f133c0788547009d16761998545060217fc37b830d115617ac165831d14020fcc7cb405b80b6420a2a3c58f1d11125e51d8a3714721134511448581561212231c49708c50b5e26882d686970d2c2a342f58a9e0bd2188c33706210c2e2f5830a865f0cbc2ce457585e6043a247c14d08a603e2035c5ed00d501a630680688343182c0d041518bb60542242c0a50c9911362fc844c8667077c455432b890a125c245883483bf129c16482cb0666123c0ef83010aea17dc195830d11e60cdc4f645f7a0ae0cdc18689e88aeb23d419b830d13dd123e24782cb0666029c16480f10ea21f943b485931c8d154e0238e28891f0b2c0ef8333091e0ce41a2890c891f20a419b87f087db0b3c086433f867e0d1419b8822867f241c19c87ea8667029c15781b90666046c165871f01390cce16582af09da06e4199826b011638a2199c2cb055e06e43d887e8811713b407982cb055e195c31c808b1e8e1dda195d0550bc23f22053c4a70592077c053832b067e18443ca85f703be029c195833f0c220c042008333044e41543894333859203c43ca903f0bee0e1c7ea87128657129c0ef80a70596))))) (q (q (q (ReplayFast.packedGroup 6 0xbc02a842f20b10156017800501fa016402a802e854f0d5c356405585da015202cc00500b2000c01784c70c2e0ffc2c94059800a00bc02c80fc83bf0b2c0884059800a0b241f682a7005e12bc27e81df02ea01620efc3750192000c1b8828905860fb40ef879500b10af63738720854f00bc00181f789fa2562017c005005e0b940fb848d057a115c15342bd805e00140fb800305920b2c08883b70c0611640f68615078e271420b83fd05790f1e1cb81f6876f001417284b908a6384430041f7800a00bc17280f300060b2416581110c7607dc22b83910b26185a192c93b11ee242c4a1893708da1fba0fbc005064a07dc21a4325800a00bc17280f300060b2416581110c76114c30b808b886a1b3c1fb8417070900be002802f091a022c0f38e6e811700bc002848d000641640458325097207b400183ab8de60eaa1cbc5d10bae0dee1fe8374864b022c30042a78c2e17541ba81e79ade1c32045c02f000a175c1ba8d6f091a1c32017c0050ed212e404585cd005d022e00181490d9d00be38f836e80070014045800305920b2c17283b707da0b3401781e7054e34f42b3860103220d2c1aa832f0cf6378440d42a785ca03cc16482cb0a9a18ec15386030ad606fc1c88434854f1c8c25c402f800a000c17280f3059a0edc16582c9011600bc2638d3d064a12bc2fc83d1054e0dd40328264854f0a9c6d686951fe50cbe1ba836f00ca0cbc13243258592180c22c856d082205e42d442b589be0332017c003000a00bc2c883b7086900be16682cb19f600bc133832f03a620941b6402f85ca03cc15a9089005e357a001c005064a151c00283250006022c2b381cf06963a24130836f0dce08241aa80550cf60b243d94355894e1ee2192c3250e2239920dfc607037d0a0621a83911d8e18ea0dfc1ed106906de30084b880070014001858f1cca3a243884003800606fc002808b06aa06dc2c8836f06ea10441cb82c906fe01e419282810c0615b41e08534850312bc2b685a8836f001474481b705010d5600283550c2a0b8c22f4355800a3a24192c003003d0a061ba836f104a35bc310826905962852001c00501160adc13080031d12180425c85210592083e41981ed894e1dda0f1c4cd0809000e00282b704c2022c2b686030006185a098c4530c2d0016002868907d20012019c3551afa00242c2400583c600141e38e6e800b00140f1820f00660b24166822d03da1592019c1e3006606f40da81b9050204c2148c4350d6210e2140c39507320e042c48c530b060a44140414185960d72098c1e3026200cc00283750e9e1ac421c8415083613f46ae820f07620c9448a8140841f00140f18033041e0b2c172822d044638a42958529003200fc1bc8d41198e16142c4807a86f3162c7c24281859608f2107c1e300660b2465e8f35069a12dc19281310e9e1ac41ca84390b5a106420a8417028307ac4e2821302820dec5fc8baf17fe3014600837908d20a02098c005003f17dc1ba400583c600cc15d82af0552001416482cd0a8a0b2c1728aa31c520064102813103d208a42b28603096613f400f4131997a3cd425b834d02622712102cd671fe21612002c1e3057608742e784b7069a00140ba8830800b078c2e48cbd043a083c15482b9057600cc002874f0a3d001621a82050cda00122e7c1e30b9b087430045c983c6087410783250c020be425b86508b030764056859b06dd07b679a81ec8aeb359c29385848aa310e420d866d0b09147e21c86cd083614d21d7ceb30b09078e3ab81e30a3e1544300834d096e00cc2a282cb05ca38a436d89c500320eba2a8c51f0066078c74382cb0aa217641b785a51021154616581e30066161c75785cf0afd147e01981e305260b340f180330b0e39941ba82cb0b9a2a8c2bf43c780660a4e2c383fc83c716042ba81e284031e6c50641e3869a12dc2908830806700cc14981e3040239bc135cdbd05c908063ab81e385260b34164803303c607e615d822d0abe07b20f1c2cb040200cc14982c9059a07e430083c70a3e078c83e834d096e15141b783c10e490806019829305920b340fc8601078e147c13581e384820d3425b8dad03c62094217808f155e21cc10085510602252228fc3bb20363d3a1e3c1f90c0220b2135c1f90c0200cc1a684b70b9e38cc135872483f30b2c14983c70c060d3428f82cd04821724164803305ca02242eb8aaf06de408c0fc8871061a216a1e3c3c70b91011e02383988b931d0c019451f852600cc1dbc3bb065e3d22149c03305261af46ac42938a3e00cc1db8fad05760b2c115829310210ede28f85e90c0e0d3401983b70b1a17242ea839506de0b2483287258a6220d21dbc3fd076d17a630084b68a3f00cc1db84c18ba20ff66aa8710878f13f425943b785c60c94318433f9dbe1c92176c5d509ed0ba616681ec84d70ff41ca41f984d607cc0fc8be084d72f5c1038ce882830edc5eb409d813a0bb41748caa813b3a44677403380660274260833f04d60c9430084b7028220fa19fc09d101a09ae04e88290a3e02720e1cb1107122baa04ec26b0386027441140598bd20162135c03309820b2c135816f078e2c4a135c1c3059609ac019833f09820dc41a38b39150e2c4c06b885290470b2c01984c115de0cfc589885304b62c9a100cc0319ca2bdc1008dad1a1d070e01984c10386) (q (ReplayFast.packedGroup 6 0x4e465a811917e5016625486a706fe1b22021c33f059a0b941658365000604d40ef83af06de0dd402c83471afa36640448df505121a9c2b685210322001c02180d6875f0b2c1d7836b07e50ebe172833f03f206fc0ef8365000604d41b88d99018a37d4161828905161a9c714801920de0eb219fc36500060cfc174c2e506ea0ba46cc83af1be90cfe19f82a90081095625484c704a90cfe15482e506ca1ac465e8003026a0dc46cc8df5015a0ea419f436585920d92088c2cb186a04421d7c2e3075708b42958222872f06fc237426f84de14da181c3a706050d9616583970d520d941b7439785960fca1b2cded07e50d563008e37018a0fca1a8cd9908fd0d2e25d8e290032108c6cc847a867f159411482cd03d10c0e16782cd0fc50bb60c882cd1b590a460df82908527159440c42918de60eb2144c7eb02f10a1e1b8828185963782135c2cf0211095627f80c91c66106421c420f9e7200a41f341f9850e0d420dfc0ab01420b0a002c005170503664e28d2507721f9206bc86710c61f4c18180d710b9010e253849d126100ce6df826a8007000c01983e905c9000e019800301da36f46a786af1ac1010616481408067000c0198041008612cc6e48e7505123b5c21840438ea211dc31e40418006010c06c8dc90996060c17280411735036600180ed008637240c182cb11523a7c06c905e8067180c00180331c8a00cc0df800283e30cf411641bf8c320e52045c43500520fe41ec8d971ef900ce00182790066000c2cc834d0116271420b86ce8117000c0df8d4509a2357c019856d0592077c04587a2837f000c01980430306095420c8eb50871010e21a80338066000c0df804303e241441ca41f1829a1d443008e6308ee158c78390588087000c25b84b90086078e3a8847680872f8c02185b120b1010e26780f11736010c0c18e051d0e0b2c1b28a0a837f000c0df86190066387c1ca41bf8066000c0a6c4cf09a20e5202ac5d906ea0f041b740338066000c31e84b305da3722019c2c9037e00cc00180550c2e073c13c81df0b1a073c7438611029906fe02a80030c0e18f41a689c4829b19bc70940559c2200ce00184cf099612cc00184cb09a2185402a8b0300aa073c0198003099e132c0fd83aa80ab015416483ed00150156001814d0e8500ce164800305ca0fb40a68092805f16846634005826e07c43bd4003800a000c3bf87570572155a001c003005e00cc1498e6e806700bc0018005006601540df87eb03c60b24165822d197a0b3431d8aa305520ae41c8855083c700bc01981b503c60b2440c876505963b920f1c2cb005e001400181bf05520ae41648cbd0fd618ec1c88eaf0aa106fe017803300aa000c00281bf05920b941168229197a03cc15482b90c76078c0fc41bf806600bc0da81bf041e0b2440c420f805e00cc0df822b037a000c02a8c370eca32f431d81f907be0f7414841f9870a14b416590030b0906fe01781bd00060ae40df80750c76078e1ef83dd087106fe01782b9055206d40de803300aa000c1648cbd0c760e140f181bf05962a8a0f1c385074a02b20dbc58903c501560dc87c4806700bc00180550fd606dc01982c9059632f40bc8565041e088c1b7837503f21aa2107c565042e0ae40fbc5ad0a6d03f651e881514661bf44f84033800a000c0178055036e00cc3f581b9059232f431d838105c60b2c2de845a806712e422a84510e9e185c35882e5059213b416584111fc606d410e866906de166c0194055805e000c00281b703ee0b2465e856501fa0b3417280f3059232f431d82cb0972114c30b858b03f2088c551857500a907e635882170b0107de0db802f000a0b2465e81f701fb1d7c07e843483ef00bc0dc81f7097106de001800520da06dc30141bf9ace0eba0dbc4af086900be0018005005e0b2417281b70b0e3a1c744805908a6115c30181f90ad206fa0fcc5870b4242120dbc005005e0b9416483ed000607e43008521036e115402c819106aa19ea0dbc02f0592000c0fc86010a4200140db80fd041d06de01781b7000607e430084b90e9e1ec20dbc02f0592000c0fc86010a4200142c58e89036e083a0fcc56d000a0b9407982cd05960b243018059095e11542298e5d0c2e159c0ef863b00aa359c2938585047a3fec412837080ab0e142bc8536805f000c00280550b0e3a1c017845105960b3c16686030cd20dcc2cf8569039f0cfc732402f80aa001400185871d12073c30084b9005e11742d08adb01e63d3c79041cf872e01560018055039e01240fc41cf800a015402480030b163a241404055876e001416483ed0006073c290834b00aa1bcc25c81ed08ba300c0798d251e4208121a5c58b1d1206dc0f6867a839f0edc0018005039e0d2a1dbc56d05920edc002856700f2180c16584af0de605247ac83f30d520dbc0628e36876f0014001858b1d120d2e836843483f3416479085891a92160a02ac74f0f6203f2017c4b9037d000e0028003005e131c02a82c905ca077c16680f30c2e18ec1db83910b2607e402a82c905ca001400181df076e1154301802f098e185c079863b0722164c1bf83ed00b20f1c0c885a906aa0d2c33d43c78b8e41e21dbc005005e03f416582c909fa0fca02cc73920ca0dba02ac05900aa0aec0178005098e0b240f08e11045507867d681b50fc2078202ac00300b2) (ReplayFast.packedGroup 6 0x317c06982e508ba06f4167863b06fe015c4598091021a07b403140d38182000c0c586fb01d6042404940c18006062c06081bd0c7600a40698109015218c2069c2e30183018405482e508a63844719822c80c30b2c0548061037a000c0c580d30c620b8c030c00306b200bc027818b05ca0b3c07982cd0fc6068c030825f0066030404f8cd704aa07a433b86030ac9095633380031fd609540f68aaf124a247a030c0a900c1095612b82190279018616682cf00c21f8a098c09f03d10186172845308aa0b340308223026207a404f80ab087504c61d58385126a10d2030c455086a0b64030846e805f000c0c5802f037213b42c582cb049607f40988e29003200fc13682b104aa097e6cc809284ab12cc25d8d991e6a356c720847e822f09540928117175109566448119177507f60dc859d0abe3c4a098c02f059613b4079863b0372092c00182cf0b16062c09881fd021a024a125c0330cce030404f800883fb033c1c183a3074e07f2098c02f09da162c09842099f4a12ea0a0c2cb0c7605b40a041f99956045c66541e18a9614fc5208305158506d6541853f185506662f68dcc81cf0eb471f8e85015608fa050c21f0c01018e16586310066018c108809f124a027480180e711dd00be05482cb01423e9401781bd0c7600a4001818b0332028401781b5037a18ec014809907be0e0c0fc40fd8c9202661b18098814300bc0de863b014203f20efc0290333043431440fd800602a4014810d0316207a050c003005e06d40de82cb0c76062c17180d30c6200cc04f80a1047a13840ef40d39e7a18ea054c0c3006500be001818b05ca0b2c06982cd005e38a401c80fd1f4a12ec3d68fa51c5200e4054834b07562a8c56d40fd805e0b9471480390006062c07e8fbb0966024a07ec02f05ca38a401c801900060b2c16680d301fa027c050823d021240c427084bd097611fc2db8ea90ac208a207ec109206212ec07e80ab058a412a07ec4e1015a11fc0cc83ab075900be17282cb059a1adc079800301fa161c2cf83df07ba355c01782090556078404f85a50efe15fc6a0822283c302445378359047a07a433b856309720782104c2cb0b0e167c6ab82e50f42114c74341f98212138423f40fd85ca0b2c16680f301fa027c11e8141086907860bd818b03da2abc492890f064a0c8c48b41df88fe0e0c1d385b70b0903f617280f30efe0b3435b80d30596000c0c581e103be03f424088b302f20e0c2de845883bf1dfc172800303163eec0ef809281fb0b9407982cd000603f41d38d9503e103f616587a1095603f41828aca83c31dfc17280f3059a17f40f881e109721eb20f8c56503e219da0f0c2e506061e840efc45303a7185c2c4843482d32c64141414181ae18ea088c60b0c1a29aa02ac2bb00aa3a1a073c47d022630b4653824b1945035e1ee8e3a818b165c5a94079960e1c645974065966a1354592406187b20e1202ccb4d167a13545954043887e40ca019c7091ac200e4172400984ca09b42c581d280070024001806300660dd2004c00305ca36f41ba80031c860b92001c2c90012000c73a82811b91010606482c28007002400180411e0e0adc7328f49029e417414781408083000c0048ed30869000e001804106de00241ba82cb02fe166c828843680830024020829f08690106001800906ea0dbc0bf864c8007077c020804305761bcc29e816900b2000c0848061187e180425d8c43015101862eb8041808601641cb82cf00060874300804080b3002426780f10c7a0b2c3f581e3059e097c33e404383be00240018e6305960b943ce80e700860ab415f805907460e9c0304059815214f4300859b0ba63a6a021c00905ca03b407381df0596398c00180410c02010c0fc856706aa095a021c0090006077c731879d05ca039c0208f3505520ae402183a300c1010e004800303be398c165879d05ca039c020860105720aa479a85390c0612041668aa301b60a641f9816f06d636640568e9b08fe107c21384d30b0a0e141c380430cae2d042f68059127e136419b8a7280b31a8c37786528087164c537804300b22d747968337151501664a8892f0dde251a021cb3f09d629d44a0864b168d010616c80a880130b241b2800900860dd4020858f1aa901061b2804306ea0024020836f00b2419413580030de60b2c6fa835d0b360eb414b806480830d94021836f06ea0164832826b0012044400182cb05ca01042cd82cf052e37d414486a701ee00641d68065898214c202cc00306ca010c1748375030a00240f084c107e1010e1b28009056e077c216853c80130d9400181350086002469e81b900f215b4290806506ea08241358059072a035a032c365008600241308d55050d002602183650006077c032836f06ea09ac16582cf059a37d4062859b00f21bcc1d68185026a166c004906e818b000c09a862f074e0a4a032c065059e03141b58191821218c2062c1df0322010c1b280031ae204d41b880c5058609ac1458df520de0a420c8c00306ca1ac41548043059e18bc1408371015a09ac1d18df480cb0b8c02140598952101a021c36505ca010c69e805906ea019413681398b160cba02cc365008634f419f8003026a01641b582550ada14841ca82ed027233340928bf280b30d941b8800305ca36646fa80431a7a0cfc09a856d0a420bb402c855301af))) (q (ReplayFast.packedGroup 6 0x10d20dbc539001200ac21a800b18a606440698003036e0e1c0c741b780060024005843518a630ac29c802b0322034c31e8c4d071a063a0c8c1b9100d063e61585ed15062bbc4908f010d8a063c2f686ed049210020c7caef0f7e1bb2069c00b01a604f421a80090006314c02783591e6a276c297837f0c7a3c5c2588b6f16be152c68f40d3886a0024001800b18a6013c1ac856113b6063c0a3837f074e22bc31e8f17096205b45af80d31a260e34588418f801210d4722838501171344045418b8fd22d72094cbeb023232c207ec7370802165c38040cf85ca033c0fd400b80060024005814701fa134456387a306fe18f40c590510006013c1ac85af074e3cd44ed812881fb0024005814700060d640c787a3004601cc00980211d923aa456386151cda064402780fd1e6a1f1c3d287990e9a1e3c650878683232b1c03980a3084a185471383730759063e004800b028e00ac1bf863d086a063c7d28003009e276c1ac8129074e24f4709418f86e6176c04c414780ea0e0c3d1400b8012002c8288146831b1bb409f8ec50d8a11120bdcaef044e184c335817a831716242688c85115e1e8c0c3c16d01ad051e0a38009001613447048d4519ae061c2018009001613440018ac7031e1e8c0ab80291b2d061e0048003158e0e143d141478012002c8288009000601d43d183dd0052335c6a28d9707f6063c82f400b8276002a07ec7a31ada028c2dc40d99b2e409a061c63d070a02143d18bdb1a29002e004800b086a172c30c839501520362005c0030186002400587a301fa06e473184ba801701cc04d80a3014a2b1c30a8e27028e002c0274147828e1e9207ec187086a0064014802b0012000c25d80f10c7a133c07e893d1d76063c0ad4187886a00642d38009097603c42678e7f0e1a056a0bdc7b5143d02862f680a08187002403a87a302f60e042108435086e172c06180d882f7375400480750f460e0431e84b3001201d43d180291fc105e658a8b0f162501960328b4482a308846948530828715940ba85ba825312c478b84df00b2347207bcc2b13b6313405a854f071a113c34f86a10d8a1bfc2ff85df0a1d02160308085161103ce0d280c68097013c4ed804a818f17b438590371ad61a441c681ca816b276c24d8c4c814317bc5bf82311609025e116833d0451012e0258b568123344c68181c300c208c4042c389071a2b8a030c38b071a2b52025ca7b1c322522023c097126100be2a08150801738540b0857e801302a4165802f000600240098021013602940c3806101ee131c00584af026a23c2005c0090006026c0c38ec90126002404d80a5001602d4736400b8012029400980210006026c0c3806101ee00bc2548455098e028c03a806f00e6028421c82c5036e013c3e38db50f261d3438e804b0f950026004808504d6002a004c0090fe602140238603000600243f9808506b200bc048867f09f609ac0c680c70c2e11ec1a68d4701b2174421c8e09009e276c0c540d39a32340c2b88d20812f2c4470c8a648123097c042c009005e021427e84ed01b612040018359005e025c09a8f350c023eec69e8539022e30ac54180910a0220ac2358812812f13b40fe8003005e34f424080db012e0d646cc8116812f30ac4ed854f012e20bc41584291025025e3e785411899021601784fd010a0b3c0c84085805e021406984c91c123cd409a8fbb0012000c1ac811715de000c0bd8481185606d404b40d3810a00bc79a81351f76000c0bd800906b2045c048cc2b150606d40488a6f20c10246280850f08ca0e342098a0906922a3a042c00306b202146cc8091005e02e62c484f6810b00246cc8481000605ec1ac811714de30ac4ed854f0f9d0026001802f098e02140dc84ed0a8e0b3407986b70252116402b860303e2034c401867f017238c400440d3805e021409484ed01e6131c22c8179019e034a094c085005e13f400184af09da12a47dd83590192024602780908193131c72e4085805e02147948085005e131c001845908ee032433f8d99025213940a181e90c2e317c2c941e9809e0d640efc9db01d703ac0c5ccab02322f9a0a1ce87042904a66cc840681d704740948ba881a71ecc04940c984be021601784a9010a0b3c08680c189fa18c2042c02f09fa00bc25784a9098e0214050c0031d0e013c1ac8fbb0123276c08b408585c600bc25784a908aa03cc166863b03e20214001804f1f760d6427b8b6f0b260fdc3c2838507560a642e286e5022e2bbc1f289210d4a30aa042c0f3059a000c2548fbb02820244031809f019208f41ac811702a62482031c439015608f42a8402f800600bc04d82cb063600cc764818b022e1e5c3c840619d9218c2017c0610372018c165824b03fa00bc0428434812f125c626406380c206e4165824b03fa0b342768003031603cc35b80630c060b340f887d903bd018e03084ed03720b2c12581fd08a6357c21a406185960184001802f03160d6404b80a105ca0b3c0608667043e1814084894b00c503060018603009e0302050c6fb014103064a583590316276c5f3812519950286001818b04bd025e03084bb012e0b9405082cf0006062c0c8409780c219940308097037a38a204bc209097636640a184b31c52006404b847f1c820b641d54097812e356c1168223013e188a030c2cb00c2000c0c583590182) (q (ReplayFast.packedGroup 6 0x6940cc408b89463e1a033ca6f00c72bb411b8b6880c318343048a84809f254c8268948809717fc37b86c10a2e3f4c7478ae6808f061c016402b8c1a179452e802b14cd00ce3058b3c80570e3c7bb8eea80173a14073802b0131002604f84ac800f0b2c0058007085e002c0198009037a06e426582cf05c60362019c00306b2002400584cb000e3a1c0278e630b62058c7d281a313b600cc1ca84b7069a0242019c0090016132c0038e631f4a0c2c0018e87009e276c0b185b106b2083c02580471f4a0b3417280ed1cc6000c0278395071a00cc70880608067157c0618d15074e2f6c3d14019907604740938c92800f0b2c004800b0996018c3d18023002601bc3238ec90ea2026c00c8aef0006013c1ac80070066022c09a80670125022e76485af06b2276c105812880cf30ac541853f0115018e0058067026a00a400c8aef00060d64003800909960434031867d0cce180413f853901161434279409389fa03aa031c00b0012019c09a86fb01e200a4086800700322bbc00183590c06180429c8063011731346158a8314d217bc3204067800e00642d78003009e0d644ed814280c713f408b40198012001c77387a30032002c26580630012001c77387a300320b3c0058067033e22a43018141033e00646cb84fd0e8d019e00480071dce1e8c00c82cd0aca0182031c2e303720b3c0a080d880c3025c33b81310065001e1658063059a002c79a80670012132c001808b0f4601c40378751201a055c17180610126001a030c0a50146013c2da80608127028c04d8c5d0aaa3aa41628224800f2f6c05280a3013601d4037807306b214bc80b8e270aaa065c00389210d2e13f468f408b8172006401282cf00ce043403182cd00163cd4004800301e20b8c04583a5069a12dc33b8ea903b2060404e81510125022e031852f0a660a546da80630a5e14cc14a800901e20094167806700163cd42d58181011502761ac892506b220ec0fc89db1856152417d408b821a12dc054809280c7002400580030ac2018c3d1809b014a1d4421c8eed0115018e2b082cf059a000c1ac80670012043405a814706fe14ac293863d069a12dc04e80cf210a314c2c280c50b1633ac04f8062819f013c52540c5859a42142c2858b047a2a8c04f8033075502d605a80b9801213b416780190016132c6cb867d02aa381c81340b5859e019c08680030ac20d64004800b099603c425b80b50a6e086405c804f03bd02e66298395070a0fe420a8671156502d62b08067001203c425b82cf021a000c1ac80b5009e335c4ed803301d502d629480090ac214e403385190016000c0f5856f059e043407882e301b60b342658e0914de0d6425b834d06160e541c280f709b633bc6818d131956338c36180850ffe09348488e830eb5019e165806681433bb42a8408b809e1f42033c0090016022c1668135000602843d18067013600cc3a28ea918ba013c03040a18012002c04582cf027a0e9c3ec8fb7052a1f0405c83a7027a361c26583951cce0e12045c08b0006002c09a85390012361c26580a10f46403462e80db009e1f1c3cf87b7093a1bba050c08b001604d41d387d90b460b9427883508117002c29382cf116609ac278847e80cf0b3426587a3002601bc7648df50c8d002e165800a80c32f6c03a807306b21f1c4ed857a8017002400587a300062b1c26880a5013610da005c0610116002c05a8067191e0f443c04067800600240458fa50016018405a804f13b62bbc01280a1070e0dfc297806706162d7c5b485010a7e033c7684067829a03c423b902b02562d7c54685ed00ce14fc4a78e1916c5028601582410006013c1ac863d1f4a276c5af80a1027a2c5c1c68b690a7e3452050cf170962344c0508d02816b161c05a857d0f020e0c29740618116018400484d11c2102861c6810880c300ac004808b018a000c00580b50482013c05085630a7201841ca814d01e240ac0958b5f00cf2a3403386bf1f3a033e4e1895a80c3013c1ac863d16be01844d68cfe816b00ac6298587013215fc1ef80b4818b157c2ed40b5847a027c21b40a18006158c2af853913b62a0c615804f0b0e15f41c0863d016a31347b08d92811700ac0058003001210d462980d3032205b404580a1070e078c1bf80fd02960314067854b0a7e2d9a0a5c3591a46341c0bd818a81fb2a0c615853f031d028600584350012022c06980fd014103160628b5c8143000c1ac802b18a6064431e816d01422bbc0a5871316ba2d04585861d092a1b9438380c51a0e170c1b48752829718f40158c53032205b40018359029605e41c68d1519fe05ee29f854b0dea2d820a5c00306b2078469140fd801218f4005843518a600ac0c8808b01a6000c61585ed189a2a0c577838d036a34ac78080fd1ad1022e21a80091c8a022a067caef01fa05e46b58497034a1204067410996221bac532408b801218f40db8539086a00ac0058c53032205b40698aef00060d64050808b0e262d74376861f0b7e03160628b588117022c0048147001610d4629802b032206dc0b683eb00060ddc1ac817b1a2e33fc688857104fa10341ea868b0c9e00a4084821f05c62f940908c7a82130b9467081951d4a08d4684824f0442311c5f281090296322a0bdc009001610d4629863d036e00ac0c8816d00060e341ac80a102f5022e1c280090116) (ReplayFast.packedGroup 6 0xf406981f9007a39942c7812b005238f41be412b807a157c02881f90bfa04c425d8f4906ae399476f8faf062a04ac14d8485015904ae0d285fd1296001c095413183f200f473282a103cd04ae0468ec30dee3d54083c6c1028500f60fc8051000e0c542fe856503b600f406c85911d8e1a4c098810708120e9c7cc8dd50a6d00f602881f90bfa15940ed82af027206cc0dd84351d8e04ac39881d9026211d40838537007a0ed40b5412b9d8e159409c81bb0366001c0958107081203d41de414b862e1d9a09cc2d103b60abc34982230b160dbc33382d3142a0992098c1b305aa04c2095c56505aa04ac31a41318aca06ec204812b81fa0e9c6ea816c81671cd41e64051816604e40598051010e164400385fd097204ac1578f850e6206cc0dd807303b2034409885651f5e28547a4413185a2285410c412b894e02cc0288591000e0c540c5827512aa0e340a5855f056604ac098811b0bfe14040d28d3e8297001c2fe83150aca0bf40ed8f670ef2165437b90850bfe37642f08fce80a302cc02881398e6607e2028c007062a036405982a10166052c15785fd0972129c00383150aca076c7868051070e064c37b86c10a2e069409c869283270c5c7ae414b8bfa001c54a818b0db20bd2059c007062a17f40fc82af016616440a581db05a21a4c0d281fd00ea08641ab84310bfa0d342c881930bfa12dc1a690850b56085210ccfa705aa042a10ac0f909c6102c37441fd8b223a242c881db0d2602d425c8ec700ae06ec31a414b8bfa1594069cedf1e9203261ab842a816707e400383150bfa0b9c01481a50426087c0a58519016a0b44059834d01921ac40fe858b0aaa16b484240c98052069418a80d28167001c157835f03d6091405980c9094e083e01481a503fb3b0c40281fd1fa502ce2fe84a709721b6426f8cf71a1a300413980b30c7e0a720a5c1f9062a17f42b28faf1dbe3d241ab814b03da1ac4356414b9e92399401481b303ce03243588a15029508266b2837483fb17d479741fb84263d1c1dd40d381a63b0a0c9cec3078a20140c983d3108d07e600381f18bfa255a03ac07300260094037807520ba3b8a06bc4cd01ae0e441ee825d080907b600380d9862e0362069c00707ae07b47aa80d283db0f14195848b07a507a6039840e83170c740c541e385a229ba0f0c5030419077e2c48e46832b1b544be40d1810e16247c284d1032a03420ecc0570c85070e7ed870a837b3e346cb419582fe164404382af1f0a1cc411c80ad07b622bc32a8c531ebd05ce0b98194823b18341e14015823a00546cb41b99e7e1e2a0dac50102a102762f6861d1d8210740d6809c81cf182c45f406d80da3b62072c4a71d8502d62af81ce8053039c0148f7b016a0b240148f4501ce00a42fe80e51529062e18b898281cb02d4253831501c9039e16480b5805202d401485fd000e25ca067c7f90672259a02ac4bf1d8500a602a802905922912014c0550052060202ac055000e039a02dc05b06860d043f8405b9f46202a02ac05b00aa001c2528317139901560c581b50a722f6c180854900aa033a0dac3170316001c02d89cd10160ce41a2897911d60abc1b7837506a605bc765843d09dd065613b8da88317153c0c5418f8b0e063a0c5c317031506460d68ec2831f157c355418b800e2684072c3230bba17fc17786f681b327344d984631341034e00389b308522682067c007032101ae1b08ec280b7062c1648a4500b6062c2fe81b700d502660c286b280d70c5c04c818b062a0b242f5806b031e39a437c80ce80d7062c1648099062a27544d089bf00d639a204cc18b0592039c0c582c9032e016c069861b01b20394214809881a7062c1648197062a0c5c253840b005e26ca02dc18b0592016c5224099862e034a02dc18b062a0b2415d81af0132016c073c31713a9016e18b84a7074226844df814313b20e2c1cf86bf0d8e140436586850a4a016c1e4409983160c541648195035e3ebc0cb81b501ce0c5c4d48099132d039e18a8a6f062e039c20589b313420cb44ec40e781ce127c11b8990836f0abc72f86b106a606dc1988222836f0abc01b8d6106f2099400b8a14836b3ebc08641af8576157c809419789521dc20cac3bb1cbe1ac4216862c8323186c11d83d6831f237c1a287fa819f033c405402b8bc600aa0c5c003117501ae1c5806a830f00a445d4181863e40e20bdc45b0da2096422c416d8b4615b20b5c0e9035d058e243825a8187030c6f241518c16110a0a5c2b70e51051e2a5827a8287268423289d88283309413188a8827b26641c789aa8133126c1c4809882630c7438d40998bd6026437b85ff0bba409204cc69b013104062278f11020104ae2fa85f30da605aa00ac015184904a64ee8335150d04760c184cb0ed5045e18f86d6821b1e241888343098903f601683a708fd03de1a98a14811b1e2c04640f1893e3372076c9a7132a0e244e040eb87a61fea073c49f1355039624f80d981b20d0c1a087e681b323741a287f881a71fdc1a2834311b5033e307821b068623aa04fcf1101ca21ea04cc5590c3901ee003831d063e228a014c003013d009e014802700f60262062c07300de026c05186788187001c6fe40b9914202d618e8af481533a3c53f409f863e001c3b6409d8c16183448040078592001a04bc54b092d024e25786028123)))) (q (q (ReplayFast.packedGroup 6 0x7f415785770e610026267820f038a0024398811b0366070c077420f899e0b4c25c80ee833709a4136819b01ed07f64ad8b6d16de09245b441f98246047c3834029a0da00a20efcd8b1699019e4e58943035a1472014c1df031200a41a981ec805300a400c806683e3161c0568161082a08fa014c029086907b61b783711ade1a1a0efc1df099e3a1c21a41d9855e0ae41b5876a83ab0b5480f404b800e012a0abc3bd02ba35b206bc95b16da215c4f1806d151902360c18dc91fce0abc154843101ad01de14d8d61053e365426f86010a723cd40038299042e06e40748f431b2e06540ab80cd00ee01942ad85010119070e07b81db05a23e9c80d8dde8013071400482d301dd00260ed8e6b000e030c00481c2838b076c00382a905a603bc0e1ce6b038605c431a83a70ff9070e73581b9877a18d20d0c18305363f9c00a419d82ea159464141979b920aa421841958c8a088a0c9c9c7166629b449d81918a02128206bc29b0029025e04b838d01ad03c654f8ac1155a27741c680e301e106363c18e8d0899045e7d28117032506260c48fa5032a04d4003819d1b2a06440cb838d0a96063431386c70d0a1aec55b80b3893a02ca0cecf35031106560c48fa5000e06543018f35090206340cb819d028e26fa0cec30f01c62ac41c680f1887e03c43134117800e065c08b8ab6832b0624003817d0c0612bc0c8417d800e2adc00385ed032a182c0d0817d1561065e4f0830f159106568278ab48327001c0c8c9b3061e2a920c6c9d9061e2b120c5c38b05461192077c0570c860e4c07784608313001c4ab4117871a045a036c1ad00d905b64ef853b13ad03c607886c682cf10fc2418fc8819f2074067414b8a3625dc1a1882681fb03f4474833712ed03f61a083351215011e023802d01fa0e9c1374049871a052c29f8048829717b45a18845071a125407241318abe30da014c1db005104ae4f1833b1595049e0d6819881a3034483541178bda035c378870b0d421a447e185e70a96143a078c6a1089503960c685e30bca139c28a40d98a0217b428790750d8e17947b440d78bc617947e1854b0465034e2f6813f05be0632068c6e3089902fe64b819481633f344d8408d835a059a03dc38b09d1013e0ed8007186e088c29c81a5206e01ac4ee4049a09a012402740698bda1bb43628e8f00d6275a017c055005e17b437686c500aa3a3c034838b124501562f6805520ea253a034c1ad0a163cc44cf405b94da0ca459b40558bda3fa483a89d680930184058402f87162ba200cc2c9005e00640248315017e0b440d3874101c901260178007029500be03d8003005e0154024807b090209e42f68317024e048c24f87f9134a01a41688966805f291402a8019062a016c18b802e80b701ec02480190306372414d8fe7055210c400a4055809201ec02a848104f217b402582d1062e049c09184930ff626d4034896880ab0c5c024807b00320c542f6805500960b4408689bf011a25e202ac315030609e47f384a91eba29bc37b87a70c39012603d8003009100be20589b300b600ba024c4a700320c5402482d1022e0152024c01908e20b4418a804913922734305807b003217b43d3809d1d860a3434086e5034a27640ed81af13c21c1c09283cb0b7e0e742ca8536817f0c5c18f885881633fa44ee408d8bea3d42035c5ed03850156035805480ff125c4d9407b80f607c2025d0471dba0b5407a40498682064201ec6c10d36111c22785e71e0500a62af8cd480330064001807b003329140f88019007a0d7c18a81eb055e1ac40988e5f1b9201242c8858b00523e7c07b804b01f2102c1738c7918e6000413886591ba637cc637821105ee1a0c62a404b862a07c400c8e5f06a601242c58591055e37240cb820f090218540bd4049803207c41578dc9007a397c09886b1009203dc69d877c809300640f882af1b9200f4744837501f20c542058e5d09f2129c641401983e2012c52281f1011a012401e8315003201fc2c880d880ff00648098c3700760914069814303b607ac28c835f062a17f41738f17096a343c67c827303a2374c32c829d1b6602c46688e3d189100668098c370032026c3844019899e404c61b803b03b60c542fe83f1028636fc25c807f001a0062046c04903e200f45228209186d01260f8804b148a07c4024803d026208b43f6858b06de03dc333826480970abc522404983e22914157804903e200f40d9804b0b221cc4069808d01a203dc72f408d8b22034c39881b3011a0db474c835306ae03a400880d7048502360dd81b31b7e04ac31a859101ae33c2025c1f1034a0c5405f858b06de03c402582f32061012e240808d00961bdc2ef8e8a81e306941d0816c817f012418a8e4703d9012601e81f1039e0124157803d03e2073c02483751cbe062405f82f10455034e039806f04d101260d2831501a61b740c581b9090203c422e80490339062e18f86e082db129c025416b87b20e941c2414383b63edc31a413183aa06cc112412b83ae0a94115403d807a000c03d803d807a2912069c31f0e5d01460118013038900f6003803d00a232e40fc80758d620a9c7a44051807a01442fe856503f20abc72f835701a6164474480750861034e72f8357055e372435880070bfa065c0db83950296076c05684dd07523d8c2048537070a16b47b5403d83f2) (q (ReplayFast.packedGroup 6 0x2400382d10f4d00260c48009001e2f8c00c800b00663e94008400b831200240078075001e0064019801903120024007800b1f5a009c0154033800e3e944f1402b9f4a3ebc5464027868e3ebc7d2802b03ea197c32d86c51ba23d5c01d8be3004e04b402d893a80573e943b74027a082213a005c00f031200247d7800b06ae1ac40f8400b831e3ebc2c3800b057602641b681f103ae10bc27e84f505f211e4013810a801f0624004808d0056001c00c800f10ae037c4f1400f80320624004802b001e397c1a98511068e001c2f6870b0e0a19746e88a8d13c60abc0fa8a19034a08bc1338591036d003e01580070032278c007801181be215a007c02b0032003c80085ed000e0b44385865d12b6035c4f181ad03ea15ca007c02b00320624004835f000e07ac2f682e70066036c1fa82d10a2200dc38581db0d220b4c05b83871f7219cc29c80110d1e0b7c01a85050a0e1d843ae83211012198c06e800e806f001c1fa80db0a2202dc1c3805502da037c42a40338056006400385ed05a21444385865d13c61dbc170401183b60b5402582d305a2001c28b8387016e045400884d704460ae4551820503ed00ae0048189011a00aa017c183009a07340d0402b80120b4c0c48603095e180429c8f3500560abc72f804d05a213e472e80f715de01a406381a504ca00dc016c2f1044500ae0048603095e001c2058603095e120430085391e6a001c01582d100cd00ae30184af0902180429c82d1005a1d3c0158496805b0b4430184af0902180429c8f35000e1cac3a78047126606b403f400983120064004802f007200cc7d282bb1f5e3eb4800829b06ae02b40168049039e1c9c2c781fb03361a4c04380f28093001c0248b168067062401c802f00120064027803320020b4402b81a500b2018409185ed01b6001c072838700c6038c83d406389a2021c23388af02b202ac0de4061a00217b40fc8b0080b306942f6870b0cba001c28e8059093217b4385865d0de21a84003871905c2271a02cc9b103ea299202bc2af023610d2019c04f031200bc00480071e6a18043018e5f0a7212041a9806915de00cc24b804705be26ca019c4970bda1c2c30e80330d221b9403d81b120d6072a027c039005e00240038019009e015c58b80e313c5015e3088aef0bda1c2c32e86f10d42001c030894b071a113a027c6030902180429c8f35007200bc3088aef0012001c2f6804f0e161a4424b805705be40dc7478b0c80af27744d789ab04922372027c53915de001c02c4039805e062402b82bb00723d24732858f06ae35bc310819a8073015c0c482bb0072082409840398012001c00c80571f4a0fd40c480f9005e013c01c4061936229943468930809f16347d782bb1f4a001c027853900c639e2027c3f500c2013a031c93d0e9610aa02bc4350012001c07c802f0312006403b83f500c60914157859100ae12ec4a581db0a320d7c0f582e718da31dc13981d11ba6196414e8db3015e318436f861680c700bc004818900320b440038077097601841fa80f91296018c08481a318e101de0038f350c02180c29c806905a201dc082908f017a092441e40778902019a034c2af1cbe164430b804d0336020c36f406795de016624b85ed0c3a1b9402c89dd135e41ac4d540598bda1874372806b035a2c54496906b125500ce2f6813f209a41d4586402f8012062400c802f0066016414d8fad06ae0efc05640599f4a001c07c83f500b200e64a584bb007101667d284bb00b23d247328d6f09c20bcc23d40599f4a001c1fa8fa51f5e14442c3818f000e013c29c8e7908660582027c06900b202c2019c0290065011e6b581990a0201ea019c0090032013c019800707ea03e42fb894b097631840238063871a04fa02bc00707ea03e402b40598bda1c2c32e80670de21a84680819280af252c25d819c809f00240c485f7009a10d47f3837106ae180c24086010a72001c1ba82990d0e0f6c2c4823f0b2a29bc04e86e50b82125c58a4047960205dc4204039810a091a017c0090a4612d478b801909be01640178ccf00662c5c08f8168805f05bc2918f1700b200cc2f681de801300247d28435099a06240048d95008e00bc3008039053639ac6b0804f06ea0abc10e81b91e860ad403b8938809f0a6c7358d6105a603dc1b587310036030c17881948073011c0c480091f4a36541688aef0c0214e42f685f7009e0a6411080531e8600e415a4053803618c2027cfa5003d00be004802f0311011e836813b001100fe01f8125023e2e7201fcc6302422f0a01cce8301fd00be30080cb1b2a0752014c1cd08690026168802903120064004802f01923eb2017c039000e00ec0238539007e00ba023c2bb000e011c30a837502f635bc387404785762a8473c402f80c200ba01fc1e71cc900ee15d80b5035e04c401d80c280733eb41ab842b05363eb41ab80ad005a0184031402d8576001c05a855f035e04c42d38053025d0026014818900320024003802d086a13340ba820b05aa2db48268839070e0f3c69b80f5007e393c0fe402d886a00b40ed8061010207b41ab82f305a60b54023815d01b600e4396804f0a6e0ea4343402d85a6133425c80570da20b540164081800e0abc09c81a50376050c29c821f206e013c4ee80df10a1002600c8029031210d40048e6b05aa365c2b280811ac2) (ReplayFast.packedGroup 6 0x11047e789dd061e227202bc2d1009f05046e440178012180c30080010a7212bc24081350bda013c00b803d0016182c1c6809f0d3e1a7436282530a2e21dc44b80a719cd013e0048603095e120400082d1116222fc3ef88851126112431b812d0d3205bc6e882eb06e1012e30085390c0612bc24080010096015401e800b0f92013a02ac2d11cea372461283572021012e000804a809f182c24b404b8c06180429c84af09021ea40738497116100f601e83130632260201ec899061e21ea00bc0170faa0c3c3ed400b801621e201cc38d0465002616480090041002e18788948013002400580390c0215740008f491cca3c6c01e80c9072a0c4c15b89b3071a01745ef81ff03e600bc15e8bd4807b23044428e6502de180c3008539090222c41c6803d1e1d010618c897c8073002c000860309020b4401c80410002180429c860309020b4401c8313136640f44f04039910a22c4449838d0c1a0cd4069400b85920024005803880930c644bf400b8c02157429c8d950002002c020831313b226fc0c586611341002e00588c0807300240008039007700c446788a28073000430086030a72120416880390076011e18989e08077000430085390c06120416880390076010618989cc807736542f6803b062625e4045880b099e39744ee8ed90d8e1b0435d86e51e6e13ba01dc1ab03fe156c32b403991a617b401c88851182224c30683350e0e047c035403986be09142f6888511821cf439d889305b6183408e8b7b1d061c1c35a8fc702e500de34086b5016500261648009004300c4010403586320c4c46c403186320c4c4c740218002228c00088ce802f0c6418987f480230e3406c400b8bda233445f81b511710026001860100421d0c30080211b0a002c008800103823c6c0048d950062122416a8039002e0b041568034802f00041b7800f06ae079400b803701f6009a01cc0010382175c1b782f7001d00c60048d950c0200046c282d115de14e436b86b920a2031a004c6030c02000478d8d8505a2070425980091c8e174c1b7800f06ae0252004c4b31e36070429c86b91c8e006c2e9836f039200dc0188089001100c60a988691b0a054c828886510da062c4304021800200841ba837106ae0102010c00b0002180430180310ace00e40bf81bf1bd6008201cc001001600c4300856702fe0dbc1ab80ad07520bcc01c842720d100e630080010ace05fc1b78357015a0ea423f40318c0600c425940378242044c5d240318002002c2678d9500220b4401881bf1c8e164c01b837106ae392c2fd80bb1b2e03a40ad403782fe0b0401440318c02180c2b384cf06ea0dbc0bf8357015a0b4c30b85931cd60b540ab8d6d02e205aa005c0310066002a01ac09505f100ce2eb860080631c441ba402798ce081c5c940118c020b4401380110bae0dd41b7817f06ae07c2017ccdb040e2f32015c1ff04062e52008c0270c02175c013858706f5003e007801080530dbc0ea81bf1bd5009e014800a80430b040bf82f91c6e377a008c8210c662f1a007c1ff03de080c5e8400b801600041cb400b8002052433a40099726046462740018032001c000801300422f6c0048763069e0b443c7800b1dae1c7407a80df001e0abc0f48d75034a07843e3400f80de004c039802300e2402c3a681c7026e319462c8473064e0dac634400b800e006400080090ec60d3c168878f066a18345ed87ab00161f1c281800f055e02440f4400f8a061d8c5ed900b0e9a083403680db01c61c74716879e8017001c1a7800b055e35d2005c0070ec6402c19a860d0bda07e4035400980022f6c0038fa500160b4400481350c063cd424084af0022003c76b88050e2a1bbc067400b8002026c009800b1ac2001c0108603095e03ec05180a5026a1ebc060400b804e000405182d100560d6c005402b804e00040108013004a008c6528117004e0004052817d09c23f72013cfa500020294051809b0042004c00382d11e6a180c6b0848100123b5c09a84af01ea1ebc38a801102ca028c05285b317b6009c01586ef02f100ae62b81191741009e5ed87bd0e921e340c889dc8023026c0518073014100260008fa51d8d000600c8007001200040088fa5025500467d280071f5e278c19a8a8c801f001c3e180bf0eea1b94007833b06ce1c0c1d989dc801f03c40b386ef05ba25fa005c1db1fd6158417c82d519822f22000c2d1000e002474b8009000e0064000800f00320024000800b000e180430181350a7212bc168808d100a033c7aa816701d5002e003800b001f003c15782d11b92052a007cf2b01fa0d4c73a8fd91011002e0038603005e0b44086804d09f23972000c009000e006400580010022278c004800b00020cd40078011800e3cd430086031cbe013429c848106a601a40b78011139a13bc08386b480230b6c19a80110d8e1aec01384ef14e9009e00886c10dca1b1c35d802709de29c2013d06b0251004676c80a88003001c000801913c600040048335001f0b4400c8a8c8003002c2c582d10012001c79a86010c0639740268539090205bc2478001001e0734723814f06f2069401380110d8d009e747813d0a2d004635086bb09de03b2007c58b07f900060268e5d0b160abc122835f03d60cd416e83431eaa0734723814f029a0de410f8213082600045cc8c7518d600c4139807c8017))) (q (ReplayFast.packedGroup 6 0x9400e8031061e00640008135006a158c006880f140627f44fc82d7092227d4010c38b08ca3e0c010400d806a000440b801d0c0612bc00c8135000237240c18ed711520aa4110810f001a18ac2188028806b146400c802f000200ea012c01d0a3200640178001004a00d401dc03b0fae372426586170ba6159a01ac001147e00642b18035026a000430184af005628aa01ac001149100960198031061e000450380190a7200d40008a3f13e623e43068024806b000472f804d0d523b4c51f8a1113e6183419a8236806700bc009403180022592017c30900020c4c4b2402586820092016c00313c100ae0a38a1e805308041c58389142d007e090801e804b140409340238a7e062a010c5431a5d007e2a5828480133d6c7ba8464800b001400f80030011007e00389e2803b000445d8a4a8037000c00bc001140e0c3c18c8965000e223a004c0010302258c00081810011005600a80030c02005c82980198002005c3008a4a802f00040c340158c02001600289568027000444282ff111d003e142812108d500360b8839508062e6a002c0070009002e2a58543139d002644682ff1105001605c8001800a00043dd4005859200640028001001604d40164005801200940008b5f000a0abc005800105a2180c088848109560dd40b7801713aa0cd453e400b80163e94017400b80160004006801d07c2024c3008f35004614e455c800f060e004a007c0051a7a002a006c00b000a000401682af00020dd404986010c063cd429c84f91cba01a4019400b800200b4002800b00023cd429184cf1cba2c8c5a98b59004e2d72005c025000a0abc00f4005800a00262fe802e800b002c0048001000a04d40154005802a002c01080010056002400086010c060b440498d850a7212043ac8111000a015401f801b0626265c0708800800b36140048055001213240008093007e0b4408887591b0a18040e087cd01f2006c007837506e23b5472580bb0c620c4c00682f7000a2002007c2d1030a3c6c0148daf001d006e45a81630fb900560058021001600c40008041005600240e080010c020b4401a80150b0e174c6e4837506de006c78d808f0392054a00ac00905a200f46e482bf002900f600480930c0203e401e83751daa014a01ec03d0c0501060058031085e002201fc8ad062626a201ac86b06262382018c0010ace18045af400b80160096000825080470e6c54e400b8012002c09a802480170024000800b011a1892005c00113aa00c4000800b004600043008f350a7200ce5918b0b15ca0c1c5a9400b8012065c00080310016002407c87cd006612dc590834d16122de4673403380023cd4168874f02222c8c585884d16a62d6421f81450e2d00c600480010126008c4e9402b8056231a017c001005b008c4ea402b8626274a013c54301a100960008b5e801300044ea80090002008e18b8b5e804300041f1400980020024128401d936e0c3c55440139522265a004c00100123cd4464800100250026004801d1f4a070200ec00903821804004821d06ea0024168800102de180c240801d02221d6400b401d85a6071c7dc80451a6e10d2004c0091f4a006600088c900270c4c4ea40098e46180c24086010a72000416887590222002425580190532002c385869d1d06004a00cc603001212ac00082d102221d64240837502de005e00587071681004e4e8807901c62c1a004c2d10c02004c10b822103aa36bc0048523099e0b44300821703aa36bc110800109be005c06a81d91c1203342ad806516b22c8c59885f10a1205445a0401782663d0c0aa400985a20004301848109be00240668f43007d004e1b7852306ea17dc0098e470b2639ac6b1802c8027148c1ba85f7099e074a007c02b004d002e2f785f1135100262ad884d01be213453e8b4116622c8c0bb81dc8003002c00480010032235418c8aca8017000c005800900320c4c4f1400b8012000400c88d480130b24004800100262f6c0128017001e04d43018481095e0e64010801d071a008c2178e150015008e028809b0026017c05180c5058e00d40d3802e803b002400b800f0c0612bc010801d1dbe012a00ec00f0c06002476b8017095e008409a8057003a011a010c3130ea9003e00b80010012014404d801300be028c0118601004215740f28033001d00867638008802f0024000873e80170c64189804913ba010c4bd40098012180c00582c9002e008402580410061012e09a80010c0618042ae82c90a72120402b838d088e1a7c36287730986144c280831311c500860048603095e0b2402580178012000400580170076180430180210083163c732803d89f2185a010c55d0a72120401084cb02be3722010c38d02021a7c3628f0110fe3c1443640178c0612bc00b400b8592002c0238021001204d4005803d0082015c168804f0039015e220843f062626d200ec03d03c6180429c86030902125c16886010a72180c2578481026a0e347e78101100a1a7c72e86c5099213e428b839506ea080c76a801c8083002430184af009500f616486010a72180c2578481026a000402b8055006a00f40d48041088218e41c6804909ce3c12020c3130081015e30186010a7212bc24082d114de043424b804b862626ca005c2c90015005e00088b08017002430184af090200040258017033e015c1f7803d0016) (q (ReplayFast.packedGroup 4 0x3417f802d001a0bfc4ea80090002003417f830d000a00cc79a800f136636544ec89bf0016008c4ee906d1341002e4ec8027137d002600682ff061a00140198f350015000600682ff005e221400a800d05fe0c3400289cd026a0c1400085630ac20044004898b130a25fc248839f0206004c0a3897c802712bc3d983b1196d00260098009001a0bfc3a789cc8013003417f830d000a273430184af002a004429c8135001226dc4d48307132d002600682ff061a00144e684af0902004400a8563026a140400480191346264c00f83328033051c0108990801326bc4de80091339004e00682ff061a00144e68603095e005400885630a7204d44ee89d5005a26fc0c689b28023005400682ff061a00142b089d8801b00bc0098019003a158400680011485003e3bc838d006d0036018801d001e00340178013012604d400c80010ac628fc06f80190a7200042808011144e286c01c871680230d0c00080250022284a012c0010055003e00e802f004a004c6ca80190002158c007906d149228ac0138a46804b007400c80310c0612040068343000200cc2b18a3f149228d404b8a1e801b0074012800d0002003c14f8816801f180c2408001001e365451f8001146a00045088001004628aa007c001147e140400c85390002287c0078a10801b) (ReplayFast.packedGroup 1 0x8003000a001c4518305002d0016184801b0003003417f830d000a00047d280328003003417f8305131e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23239 : (runProg 6 (evenMask 217) (s23239,get4 s23239 0) p23239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h94 h100 h104 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s23239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4946 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z5439,Z982,Z982⟩,⟨(R u104 Z1966 104),Z6878,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z288,Z5085,Z288,Z288⟩,⟨(R u7 Z1148 7),Z5578,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z7167,Z2242,Z2242⟩,Z3653⟩,⟨⟨(R u12 Z500 12),(R Z5227 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u28 Z1398 28),Z5772,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u57 Z2509 57),Z7654,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨Z799,(R Z5344 u109 109),Z799,Z799⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2769 u125 125),Z4358⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4973 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1015,(R Z5473 u109 109),Z1015,Z1015⟩,⟨(R u71 Z2019 71),Z6899,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3337⟩,⟨⟨(R u71 Z322 71),Z5125,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,Z5614,Z1205,Z1205⟩,⟨(R u36 Z2259 36),Z7232,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3713⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5246 u63 63) u127 127),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1416 28),(R Z5805 u114 114),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2632,Z7793,Z2632,Z2632⟩,Z4126⟩,⟨⟨(R u89 (R u65 Z851 65) 89),(R (R Z5372 u63 63) u127 127),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1791,Z6747,Z1791,Z1791⟩,Z2852,Z4614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5019,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,Z5500,Z1074,Z1074⟩,⟨(R u57 Z2089 57),Z6980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500⟩,⟨⟨(R u71 Z366 71),(R (R Z5177 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1229,Z5643,Z1229,Z1229⟩,⟨(R Z2318 u46 46),Z7329,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3776⟩,⟨⟨Z663,Z5295,Z663,Z663⟩,⟨(R u62 Z1518 62),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2671,Z4192⟩,⟨⟨(R Z912 u114 114),(R Z5390 u109 109),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1833 36),Z6789,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2900 u54 54) u64 64),Z4702⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5062,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1115,(R Z5545 u114 114),Z1115,Z1115⟩,⟨(R Z2188 u122 122),Z7078,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3570⟩,⟨⟨(R u12 Z453 12),(R Z5202 u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1313 u25 25),(R Z5738 u114 114),(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7531,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3825⟩,⟨⟨(R u7 Z713 7),(R Z5321 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1611 28),Z5863,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2701,Z4307⟩,⟨⟨Z961,(R (R Z5416 u63 63) u127 127),Z961,Z961⟩,⟨(R Z1919 u109 109),Z6835,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2940 57),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4950,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z988 28),Z5454,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),Z6885,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z294,(R Z5096 u114 114),Z294,Z294⟩,⟨(R u71 Z1163 71),Z5584,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2247 36),Z7193,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3665⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5232,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5777 u114 114),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u57 Z2518 57),Z7697,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3875⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5348,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u36 Z1723 36),Z6719,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u126 Z2806 126),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4978 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1020 u92 92),Z5479,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u104 Z2058 104),Z6905,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3385⟩,⟨⟨(R u71 Z329 71),Z5148,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1213,(R Z5619 u114 114),Z1213,Z1213⟩,⟨Z2269,Z7258,Z2269,Z2269⟩,Z3733⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5271 u114 114),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1469 u25 25),(R (R Z5815 u63 63) u127 127),(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨Z2646,Z7813,Z2646,Z2646⟩,Z4150⟩,⟨⟨Z877,(R Z5376 u114 114),Z877,Z877⟩,⟨Z1808,Z6755,Z1808,Z1808⟩,Z2858,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R (R Z5507 u63 63) u127 127),Z1078,Z1078⟩,⟨(R Z2159 u46 46),Z7032,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3506⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R (R Z5651 u63 63) u127 127),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u126 Z2388 126),Z7443,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3783⟩,⟨⟨(R Z677 u46 46),(R Z5301 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1554,(R (R Z5849 u63 63) u127 127),Z1554,Z1554⟩,Z2677,Z4240⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1842 36),Z6794,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u104 Z2907 104),Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5066,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5558 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,Z7086,Z2207,Z2207⟩,Z3593⟩,⟨⟨Z473,Z5206,Z473,Z473⟩,⟨(R u28 Z1346 28),Z5745,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7584,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u7 Z722 7),Z5331,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1623 28),(R (R Z5868 u63 63) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2716 u100 100) u114 114),Z4326⟩,⟨⟨Z969,Z5421,Z969,Z969⟩,⟨(R Z1923 u109 109),Z6854,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 (R Z2948 u25 25) 57),(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4955,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R (R Z5463 u63 63) u127 127),Z999,Z999⟩,⟨(R u7 Z1996 7),Z6889,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z3190 62)⟩,⟨⟨Z298,Z5111,Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5602 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z7199,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3672⟩,⟨⟨(R u12 Z547 12),Z5237,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1407 28),Z5784,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2582 u54 54),Z7770,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3879⟩,⟨⟨Z811,Z5363,Z811,Z811⟩,⟨Z1743,Z6733,Z1743,Z1743⟩,(R u126 Z2818 126),(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4990 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1032,Z1032⟩,⟨(R u104 Z2071 104),Z6919,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R (R Z5156 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1220,(R (R Z5624 u63 63) u127 127),Z1220,Z1220⟩,⟨(R Z2289 u100 100),Z7264,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3756⟩,⟨⟨(R Z650 u109 109),Z5275,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u89 Z1485 89),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R (R Z2661 u113 113) u123 123),(R Z4168 u114 114)⟩,⟨⟨Z888,Z5380,Z888,Z888⟩,⟨(R Z1816 u100 100),Z6761,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2873 u127 127),(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1087,(R Z5515 u114 114),Z1087,Z1087⟩,⟨Z2173,Z7044,Z2173,Z2173⟩,Z3525⟩,⟨⟨(R u65 Z418 65),Z5190,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5713,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R u126 Z2394 126),Z7484,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3800⟩,⟨⟨Z696,Z5307,Z696,Z696⟩,⟨(R Z1579 u63 63),(R Z5855 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u36 Z2682 36),Z4260⟩,⟨⟨Z942,(R Z5405 u114 114),Z942,Z942⟩,⟨Z1879,Z6807,Z1879,Z1879⟩,(R u104 Z2916 104),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5071,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5567,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2220,Z7114,Z2220,Z2220⟩,Z3611⟩,⟨⟨Z485,Z5212,Z485,Z485⟩,⟨(R u89 Z1378 89),Z5754,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R u104 Z2485 104),Z7602,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3840⟩,⟨⟨Z762,Z5335,Z762,Z762⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5961,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2735,Z4334⟩,⟨⟨Z973,Z5429,Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),Z6859,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4966,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z5469,Z1006,Z1006⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6894,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3319⟩,⟨⟨(R u7 Z317 7),(R Z5119 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5608,Z1182,Z1182⟩,⟨(R u12 Z2255 12),Z7220,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3707⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5242,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5794 u109 109),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2613,Z7783,Z2613,Z2613⟩,Z4084⟩,⟨⟨(R u65 Z840 65),Z5368,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6740,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2837,Z4548⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5015 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R Z5495 u114 114),Z1053,Z1053⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6940,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3458⟩,⟨⟨(R u71 Z362 71),(R (R Z5164 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1225,(R Z5638 u114 114),Z1225,Z1225⟩,⟨(R (R Z2293 u76 76) u100 100),Z7287,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3761⟩,⟨⟨Z654,(R (R Z5284 u63 63) u127 127),Z654,Z654⟩,⟨(R u62 Z1510 62),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2666,Z4184⟩,⟨⟨Z901,Z5385,Z901,Z901⟩,⟨(R u36 Z1826 36),Z6775,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R Z2877 u127 127),(R (R (R Z4689 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z5520 u63 63) u127 127),Z1103,Z1103⟩,⟨(R (R Z2183 u105 105) u122 122),Z7054,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3547⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5195,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1288,(R (R Z5724 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2405,Z7510,Z2405,Z2405⟩,Z3806⟩,⟨⟨(R Z703 u94 94),(R (R Z5311 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R (R Z5859 u63 63) u114 114) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u36 Z2686 36),Z4280⟩,⟨⟨Z950,(R (R Z5411 u63 63) u127 127),Z950,Z950⟩,⟨Z1898,Z6816,Z1898,Z1898⟩,(R Z2926 u128 128),Z4907⟩⟩,⟨⟨⟨Z262,Z5078,Z262,Z262⟩,⟨(R u7 Z1141 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7126,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3645⟩,⟨⟨(R Z489 u76 76),(R (R Z5221 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5764 u109 109),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2493,Z7628,Z2493,Z2493⟩,Z3860⟩,⟨⟨Z773,(R (R Z5339 u63 63) u127 127),Z773,Z773⟩,⟨(R u1 Z1663 1),Z6155,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2748,(R Z4348 u114 114)⟩,⟨⟨(R u28 Z978 28),Z5434,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 Z1954 104),Z6865,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z3032 57),Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4947,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u28 Z984 28),Z5440,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1969,Z6879,Z1969,Z1969⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z289,Z5086,Z289,Z289⟩,⟨(R u7 Z1149 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2244 36),Z7168,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3654⟩,⟨⟨(R u12 Z503 12),(R Z5229 u114 114),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 Z1399 28),(R (R Z5773 u63 63) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u57 Z2512 57),Z7656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨Z800,Z5345,Z800,Z800⟩,⟨(R u65 Z1698 65),Z6715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2770 u113 113) u125 125),Z4360⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4975,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1017 u92 92),(R Z5475 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2021 71),Z6900,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3341⟩,⟨⟨(R u71 Z325 71),(R (R Z5126 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1207,Z5615,Z1207,Z1207⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7234,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3718⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5266,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1447,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1447,Z1447⟩,⟨Z2634,Z7796,Z2634,Z2634⟩,Z4128⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5373,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1802,Z6749,Z1802,Z1802⟩,Z2854,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5020 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R (R Z5502 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u57 Z2095 57),Z6988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3501⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5178 u114 114),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1231,Z5644,Z1231,Z1231⟩,⟨(R Z2319 u46 46),Z7423,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3778⟩,⟨⟨Z666,Z5296,Z666,Z666⟩,⟨(R u62 Z1519 62),Z5845,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u36 Z2672 36),Z4196⟩,⟨⟨(R Z913 u114 114),(R Z5393 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1834 36),Z6790,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5063,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1118,Z5547,Z1118,Z1118⟩,⟨Z2189,Z7079,Z2189,Z2189⟩,Z3582⟩,⟨⟨(R u12 Z456 12),Z5203,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u89 Z1322 89),(R Z5741 u114 114),(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7535,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3826⟩,⟨⟨(R u7 Z714 7),Z5325,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1612 28),Z5864,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2710,Z4308⟩,⟨⟨Z964,(R (R Z5417 u63 63) u127 127),Z964,Z964⟩,⟨Z1920,Z6837,Z1920,Z1920⟩,(R u57 Z2942 57),Z4923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4951 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R Z5456 u109 109),Z989,Z989⟩,⟨(R u7 Z1992 7),Z6886,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z295,Z5098,Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R Z5585 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z7194,Z2248,Z2248⟩,Z3668⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5233,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 Z1403 28),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2570,Z7701,Z2570,Z2570⟩,Z3876⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5349,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u36 Z1724 36),Z6720,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u126 Z2807 126),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4981,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1021 u92 92),(R (R Z5480 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u104 Z2059 104),Z6906,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R Z5149 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1215,Z5620,Z1215,Z1215⟩,⟨Z2271,Z7261,Z2271,Z2271⟩,Z3735⟩,⟨⟨Z599,Z5272,Z599,Z599⟩,⟨(R Z1470 u25 25),(R (R Z5816 u63 63) u127 127),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2649,Z7817,Z2649,Z2649⟩,Z4154⟩,⟨⟨Z879,Z5377,Z879,Z879⟩,⟨(R Z1813 u100 100),Z6756,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2863,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5508 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2160,Z7037,Z2160,Z2160⟩,Z3517⟩,⟨⟨Z387,Z5185,Z387,Z387⟩,⟨(R u121 (R u89 Z1268 89) 121),(R (R Z5652 u63 63) u127 127),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R u126 Z2390 126),Z7457,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3784⟩,⟨⟨Z689,(R (R (R Z5302 u63 63) u114 114) u127 127),Z689,Z689⟩,⟨Z1565,(R (R Z5851 u63 63) u127 127),Z1565,Z1565⟩,(R u36 Z2678 36),Z4246⟩,⟨⟨Z917,Z5401,Z917,Z917⟩,⟨(R (R u36 Z1843 36) u40 40),Z6795,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,(R u104 Z2910 104),Z4724⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5067 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5560 u109 109) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,Z7099,Z2210,Z2210⟩,Z3596⟩,⟨⟨Z476,(R (R Z5207 u63 63) u127 127),Z476,Z476⟩,⟨(R u28 Z1347 28),Z5748,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7586,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3831⟩,⟨⟨(R u7 Z723 7),(R Z5332 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,Z5869,Z1640,Z1640⟩,(R Z2717 u100 100),Z4328⟩,⟨⟨Z970,Z5422,Z970,Z970⟩,⟨Z1924,Z6855,Z1924,Z1924⟩,(R u62 (R u57 Z2966 57) 62),Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4960 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1000,Z5464,Z1000,Z1000⟩,⟨(R u7 Z1997 7),Z6890,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z5114 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5604,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2252 12),Z7200,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3674⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5238,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5785 u63 63) u127 127),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2584,Z7772,Z2584,Z2584⟩,Z3881⟩,⟨⟨(R u1 Z814 1),Z5364,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6734,Z1756,Z1756⟩,(R Z2821 u114 114),Z4464⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5011 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z5492,Z1044,Z1044⟩,⟨(R u104 Z2072 104),Z6923,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3428⟩,⟨⟨(R u7 Z340 7),(R Z5157 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1221,(R Z5628 u109 109),Z1221,Z1221⟩,⟨(R (R Z2290 u76 76) u100 100),Z7268,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3758⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5276 u63 63) u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u62 Z1504 62),(R Z5830 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2663 u113 113) u123 123),Z4176⟩,⟨⟨Z891,(R (R Z5381 u63 63) u127 127),Z891,Z891⟩,⟨(R u36 Z1820 36),Z6762,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2874,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5053 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5516,Z1088,Z1088⟩,⟨Z2175,Z7049,Z2175,Z2175⟩,Z3534⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R (R Z5191 u63 63) u127 127),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5714,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2401,Z7490,Z2401,Z2401⟩,Z3801⟩,⟨⟨(R Z699 u94 94),Z5308,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1580,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1580,Z1580⟩,(R u36 Z2683 36),Z4264⟩,⟨⟨Z943,(R Z5406 u114 114),Z943,Z943⟩,⟨Z1893,Z6809,Z1893,Z1893⟩,Z2917,Z4904⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5072 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5568,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2222,Z7116,Z2222,Z2222⟩,Z3613⟩,⟨⟨Z486,(R Z5216 u114 114),Z486,Z486⟩,⟨(R u89 Z1379 89),Z5757,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2487,Z7608,Z2487,Z2487⟩,Z3854⟩,⟨⟨(R u12 Z765 12),Z5336,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5963,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2740 u54 54),(R Z4340 u109 109)⟩,⟨⟨(R u28 Z975 28),(R (R Z5430 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6861,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 Z3020 57),Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4968,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z5470,Z1008,Z1008⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6895,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3326⟩,⟨⟨(R u71 Z318 71),(R Z5121 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,(R Z5609 u109 109),Z1197,Z1197⟩,⟨(R u36 Z2256 36),Z7223,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3708⟩,⟨⟨(R u12 Z555 12),Z5243,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 Z1412 28),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2619,Z7785,Z2619,Z2619⟩,Z4114⟩,⟨⟨(R u65 Z843 65),Z5369,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6744,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2848,Z4570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5016,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R Z5496 u114 114),Z1058,Z1058⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6955,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3489⟩,⟨⟨(R u71 Z363 71),(R Z5168 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1226,(R Z5639 u114 114),Z1226,Z1226⟩,⟨(R (R Z2294 u76 76) u100 100),Z7288,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3762⟩,⟨⟨Z655,(R Z5290 u109 109),Z655,Z655⟩,⟨(R u62 Z1513 62),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2667,(R (R Z4185 u63 63) u127 127)⟩,⟨⟨Z902,Z5386,Z902,Z902⟩,⟨(R u36 Z1827 36),Z6784,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2878,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨Z141,Z5058,Z141,Z141⟩,⟨Z1106,Z5532,Z1106,Z1106⟩,⟨(R (R Z2185 u105 105) u122 122),Z7055,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3563⟩,⟨⟨Z440,Z5197,Z440,Z440⟩,⟨(R u28 Z1299 28),(R Z5730 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2426 u63 63),Z7514,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3820⟩,⟨⟨(R Z704 u94 94),(R (R Z5312 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5860 u114 114),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,Z2688,(R Z4292 u114 114)⟩,⟨⟨Z952,Z5413,Z952,Z952⟩,⟨Z1900,Z6818,Z1900,Z1900⟩,(R u57 Z2933 57),Z4908⟩⟩,⟨⟨⟨Z267,(R Z5080 u109 109),Z267,Z267⟩,⟨(R u7 Z1143 7),(R Z5575 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7137,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3647⟩,⟨⟨(R Z490 u76 76),Z5222,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1395 28),(R Z5766 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u104 Z2495 104),Z7639,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3861⟩,⟨⟨Z774,Z5341,Z774,Z774⟩,⟨(R u1 Z1666 1),Z6245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2761,Z4350⟩,⟨⟨(R u28 Z979 28),Z5436,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1960,Z6866,Z1960,Z1960⟩,(R u57 Z3034 57),Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4948,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z985 28),Z5441,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1975,Z6880,Z1975,Z1975⟩,(R (R (R Z3121 u92 92) u122 122) u123 123)⟩,⟨⟨Z292,(R (R Z5087 u63 63) u127 127),Z292,Z292⟩,⟨(R u71 Z1158 71),Z5582,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z7173,Z2245,Z2245⟩,Z3658⟩,⟨⟨Z519,Z5230,Z519,Z519⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5775 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u57 Z2515 57),Z7658,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3873⟩,⟨⟨Z804,(R Z5346 u114 114),Z804,Z804⟩,⟨(R (R Z1706 u105 105) u113 113),Z6716,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R (R Z2771 u113 113) u125 125),Z4362⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4976,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1018 u92 92),Z5476,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2022 71),Z6901,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u71 Z326 71),Z5138,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1209,(R (R Z5616 u63 63) u127 127),Z1209,Z1209⟩,⟨(R u12 Z2261 12),Z7235,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3719⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5268,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1449,(R (R Z5810 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2637,Z7799,Z2637,Z2637⟩,Z4130⟩,⟨⟨Z864,(R Z5374 u109 109),Z864,Z864⟩,⟨Z1803,Z6750,Z1803,Z1803⟩,Z2855,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5022,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5504,Z1076,Z1076⟩,⟨Z2145,Z6990,Z2145,Z2145⟩,Z3503⟩,⟨⟨(R u71 Z368 71),(R Z5180 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,(R (R Z5646 u63 63) u127 127),Z1232,Z1232⟩,⟨(R Z2320 u46 46),Z7438,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3780⟩,⟨⟨(R Z675 u46 46),(R (R Z5297 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1520 62),(R (R Z5846 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u36 Z2674 36),Z4200⟩,⟨⟨(R Z914 u114 114),(R Z5394 u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1838 36),Z6791,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z4714⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5064,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1123 u94 94),Z5549,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,Z7083,Z2198,Z2198⟩,Z3583⟩,⟨⟨Z459,Z5204,Z459,Z459⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z5742 u63 63) u114 114) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7562,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3827⟩,⟨⟨(R u7 Z716 7),(R (R Z5326 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5866,Z1614,Z1614⟩,(R (R Z2713 u100 100) u114 114),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z966,Z5418,Z966,Z966⟩,⟨(R Z1921 u109 109),Z6848,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u57 Z2943 57),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4952,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z990 28),(R Z5458 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1993 7),Z6887,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z296,Z5100,Z296,Z296⟩,⟨(R u71 Z1167 71),(R (R Z5586 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2249 12),Z7195,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3670⟩,⟨⟨(R Z543 u76 76),(R (R Z5234 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5779,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2576,Z7727,Z2576,Z2576⟩,Z3877⟩,⟨⟨(R Z808 u79 79),Z5350,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u36 Z1726 36),Z6731,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 Z2812 126),Z4408⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4985 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1022 u92 92),(R Z5484 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 Z2064 104),Z6913,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3390⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5151 u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1217,Z5621,Z1217,Z1217⟩,⟨Z2274,Z7262,Z2274,Z2274⟩,Z3737⟩,⟨⟨Z609,Z5273,Z609,Z609⟩,⟨(R Z1472 u25 25),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨Z2658,Z7828,Z2658,Z2658⟩,(R Z4158 u109 109)⟩,⟨⟨Z882,Z5378,Z882,Z882⟩,⟨(R Z1814 u100 100),Z6757,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2864,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1081,Z5511,Z1081,Z1081⟩,⟨(R Z2161 u46 46),Z7038,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3519⟩,⟨⟨(R u1 Z398 1),(R (R Z5186 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5708,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R u126 Z2391 126),Z7466,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3787⟩,⟨⟨Z691,Z5304,Z691,Z691⟩,⟨Z1574,(R (R Z5852 u63 63) u127 127),Z1574,Z1574⟩,Z2679,Z4248⟩,⟨⟨Z938,(R (R Z5402 u63 63) u127 127),Z938,Z938⟩,⟨(R (R u36 Z1844 36) u40 40),Z6798,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,Z2911,(R (R Z4728 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5068,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5564 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,Z7103,Z2212,Z2212⟩,Z3609⟩,⟨⟨Z483,Z5208,Z483,Z483⟩,⟨(R u28 Z1349 28),(R (R Z5752 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7598,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3833⟩,⟨⟨(R u7 Z725 7),Z5333,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5871 u63 63) u127 127),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2718 u100 100) u114 114),Z4330⟩,⟨⟨Z971,(R Z5425 u114 114),Z971,Z971⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6856,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u62 (R u57 Z2970 57) 62),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4964,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z5465 u109 109),Z1002,Z1002⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6892,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z305 7),Z5117,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5606,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),Z7203,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3675⟩,⟨⟨(R u12 Z551 12),(R Z5239 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1409 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2585 u54 54),Z7774,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z4060⟩,⟨⟨(R u1 Z817 1),Z5366,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6737,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2825,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5012,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5493 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6932,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,Z3452⟩,⟨⟨(R u7 Z342 7),(R Z5159 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1222,Z1222⟩,⟨(R Z2291 u76 76),Z7270,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3759⟩,⟨⟨Z652,(R Z5277 u109 109),Z652,Z652⟩,⟨(R u62 Z1507 62),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2664 u123 123),Z4180⟩,⟨⟨Z892,(R Z5382 u109 109),Z892,Z892⟩,⟨(R u36 Z1821 36),Z6764,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z2875 u127 127),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5054,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u54 54),Z5517,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2177,Z7051,Z2177,Z2177⟩,Z3545⟩,⟨⟨(R u65 Z424 65),(R (R Z5192 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5715,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2402,Z7499,Z2402,Z2402⟩,Z3803⟩,⟨⟨(R Z701 u94 94),(R (R Z5309 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1581,(R Z5857 u114 114),Z1581,Z1581⟩,Z2684,Z4276⟩,⟨⟨Z945,(R (R (R Z5407 u63 63) u114 114) u127 127),Z945,Z945⟩,⟨Z1894,Z6810,Z1894,Z1894⟩,(R u104 Z2920 104),Z4905⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5074,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5569,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2224,Z7120,Z2224,Z2224⟩,Z3620⟩,⟨⟨(R Z487 u76 76),Z5218,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u89 Z1381 89),Z5759,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R u104 Z2489 104),Z7614,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3858⟩,⟨⟨(R u12 Z770 12),Z5337,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6029,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R Z2741 u54 54),Z4344⟩,⟨⟨Z976,Z5432,Z976,Z976⟩,⟨(R u104 Z1951 104),Z6862,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z3021 57),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4969,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z5471,Z1009,Z1009⟩,⟨(R u71 Z2016 71),Z6897,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3331⟩,⟨⟨(R u71 Z319 71),Z5123,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,(R Z5611 u114 114),Z1203,Z1203⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7225,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3710⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5244,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5800,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2620,Z7791,Z2620,Z2620⟩,Z4116⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5370,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1765,Z6745,Z1765,Z1765⟩,(R Z2849 u63 63),Z4582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5017,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z5497 u114 114),Z1070,Z1070⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6957,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z3491⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5170 u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1227,(R Z5641 u114 114),Z1227,Z1227⟩,⟨Z2310,Z7293,Z2310,Z2310⟩,Z3763⟩,⟨⟨Z657,(R (R (R Z5291 u63 63) u109 109) u127 127),Z657,Z657⟩,⟨(R u62 Z1515 62),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2668,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z904,Z5387,Z904,Z904⟩,⟨(R u36 Z1828 36),Z6785,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2885,Z4696⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z5059,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1108,(R (R Z5541 u63 63) u127 127),Z1108,Z1108⟩,⟨(R (R Z2186 u105 105) u122 122),Z7068,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3566⟩,⟨⟨(R u12 Z441 12),Z5198,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u28 Z1300 28),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2432,Z7518,Z2432,Z2432⟩,Z3823⟩,⟨⟨(R u7 Z707 7),Z5317,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5861 u63 63) u114 114) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2697,Z4305⟩,⟨⟨Z956,(R (R Z5414 u63 63) u127 127),Z956,Z956⟩,⟨Z1903,Z6821,Z1903,Z1903⟩,(R u57 Z2938 57),(R Z4915 u114 114)⟩⟩,⟨⟨⟨Z268,(R Z5082 u114 114),Z268,Z268⟩,⟨(R u7 Z1145 7),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7143,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3649⟩,⟨⟨(R Z492 u76 76),Z5225,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1396 28),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u104 Z2498 104),Z7641,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3862⟩,⟨⟨(R u12 Z777 12),Z5342,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1672 1),Z6325,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2766 u113 113) u125 125),Z4352⟩,⟨⟨Z980,(R Z5437 u114 114),Z980,Z980⟩,⟨(R u104 Z1961 104),Z6867,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3071,(R Z4944 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4949,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z987 28),(R (R Z5442 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,Z6884,Z1977,Z1977⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z293,Z5089,Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R Z5583 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2246 12),Z7185,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3663⟩,⟨⟨Z535,Z5231,Z535,Z535⟩,⟨(R u28 Z1401 28),(R Z5776 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u57 Z2516 57),Z7659,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3874⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5347,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1712,Z6717,Z1712,Z1712⟩,(R u126 Z2800 126),Z4364⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4977,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z5478,Z1019,Z1019⟩,⟨(R u71 Z2023 71),Z6903,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382⟩,⟨⟨(R u71 Z328 71),(R Z5142 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R Z5617 u109 109),Z1210,Z1210⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7244,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3722⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5270,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1461,(R (R Z5813 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2645,Z7801,Z2645,Z2645⟩,Z4146⟩,⟨⟨Z875,Z5375,Z875,Z875⟩,⟨Z1805,Z6751,Z1805,Z1805⟩,Z2857,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5028 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5505 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z2157 u46 46),Z7001,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3505⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5181 u114 114),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1233,Z5648,Z1233,Z1233⟩,⟨(R u126 Z2386 126),Z7440,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3782⟩,⟨⟨(R Z676 u46 46),(R Z5300 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1553,Z5847,Z1553,Z1553⟩,(R u36 Z2676 36),Z4201⟩,⟨⟨(R Z915 u114 114),(R Z5395 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u36 Z1839 36) u40 40),Z6793,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,Z2905,Z4716⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5065 u109 109),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1124 u94 94),(R (R Z5550 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2200,Z7084,Z2200,Z2200⟩,Z3589⟩,⟨⟨Z472,Z5205,Z472,Z472⟩,⟨Z1341,Z5743,Z1341,Z1341⟩,⟨Z2454,Z7572,Z2454,Z2454⟩,Z3829⟩,⟨⟨(R u7 Z719 7),Z5330,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1617 28),(R (R Z5867 u63 63) u127 127),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R (R Z2715 u100 100) u114 114),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z967,Z5420,Z967,Z967⟩,⟨(R Z1922 u109 109),Z6852,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u57 Z2945 57),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4953,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z5462,Z997,Z997⟩,⟨(R u7 Z1995 7),Z6888,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3183 62)⟩,⟨⟨Z297,(R (R Z5101 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1169 71),Z5598,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2250 36),Z7198,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3671⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5236,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z5782 u63 63) u127 127),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R Z2581 u54 54),Z7728,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3878⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5351 u63 63) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1729,Z6732,Z1729,Z1729⟩,(R u126 Z2813 126),Z4416⟩⟩,⟨⟨⟨Z35,Z4988,Z35,Z35⟩,⟨Z1023,(R Z5486 u109 109),Z1023,Z1023⟩,⟨(R u104 Z2070 104),Z6918,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3425⟩,⟨⟨Z334,Z5153,Z334,Z334⟩,⟨Z1219,Z5623,Z1219,Z1219⟩,⟨Z2280,Z7263,Z2280,Z2280⟩,Z3754⟩,⟨⟨Z615,Z5274,Z615,Z615⟩,⟨(R u89 Z1484 89),(R (R Z5825 u109 109) u114 114),(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R (R Z2660 u113 113) u123 123),(R Z4166 u114 114)⟩,⟨⟨Z887,Z5379,Z887,Z887⟩,⟨(R Z1815 u100 100),Z6760,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2872 u127 127),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5512,Z1082,Z1082⟩,⟨(R Z2162 u46 46),Z7039,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3524⟩,⟨⟨(R u65 Z415 65),Z5188,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5712,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u126 Z2393 126),Z7483,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3789⟩,⟨⟨Z693,Z5305,Z693,Z693⟩,⟨(R Z1578 u63 63),(R Z5854 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u36 Z2680 36),Z4256⟩,⟨⟨Z940,(R Z5403 u114 114),Z940,Z940⟩,⟨Z1871,Z6804,Z1871,Z1871⟩,(R u104 Z2914 104),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5069,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1129,Z1129⟩,⟨Z2213,Z7105,Z2213,Z2213⟩,Z3610⟩,⟨⟨Z484,Z5209,Z484,Z484⟩,⟨Z1358,(R Z5753 u109 109),Z1358,Z1358⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7601,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3835⟩,⟨⟨Z758,(R Z5334 u114 114),Z758,Z758⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5872 u63 63) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2719,Z4332⟩,⟨⟨(R u28 Z972 28),Z5427,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6857,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u62 (R u57 Z2971 57) 62),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4965 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R Z5467 u114 114),Z1003,Z1003⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6893,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z315 7),Z5118,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z7204,Z2254,Z2254⟩,Z3677⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5241 u114 114),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5788 u63 63) u127 127),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2586 u54 54),Z7775,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z4064⟩,⟨⟨(R u1 Z823 1),(R Z5367 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6739,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2826,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R Z5494 u114 114),Z1049,Z1049⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6933,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3454⟩,⟨⟨(R u71 Z361 71),Z5163,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R (R Z5637 u63 63) u127 127),Z1223,Z1223⟩,⟨(R (R Z2292 u76 76) u100 100),Z7274,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3760⟩,⟨⟨Z653,Z5283,Z653,Z653⟩,⟨(R u62 Z1509 62),(R Z5833 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2665 u113 113) u123 123),Z4182⟩,⟨⟨Z895,(R Z5384 u114 114),Z895,Z895⟩,⟨(R u36 Z1822 36),Z6772,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2876 u127 127),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u54 54),Z5518,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2180,Z7052,Z2180,Z2180⟩,Z3546⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5194,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u121 (R u89 Z1280 89) 121),(R Z5717 u109 109),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2403,Z7508,Z2403,Z2403⟩,Z3805⟩,⟨⟨(R Z702 u94 94),Z5310,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1584,(R Z5858 u114 114),Z1584,Z1584⟩,(R u36 Z2685 36),Z4278⟩,⟨⟨Z948,Z5410,Z948,Z948⟩,⟨Z1895,Z6814,Z1895,Z1895⟩,(R u104 Z2923 104),Z4906⟩⟩,⟨⟨⟨Z247,Z5075,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5570,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,Z7124,Z2233,Z2233⟩,Z3644⟩,⟨⟨(R Z488 u76 76),Z5220,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1384,(R (R Z5760 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u104 Z2491 104),Z7627,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3859⟩,⟨⟨(R u12 Z771 12),Z5338,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1659,Z6031,Z1659,Z1659⟩,(R Z2744 u54 54),(R Z4346 u114 114)⟩,⟨⟨Z977,Z5433,Z977,Z977⟩,⟨(R u104 Z1953 104),Z6863,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u57 Z3022 57),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4972,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1012,(R (R Z5472 u63 63) u127 127),Z1012,Z1012⟩,⟨(R u71 Z2018 71),Z6898,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335⟩,⟨⟨(R u71 Z321 71),Z5124,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1204,Z5613,Z1204,Z1204⟩,⟨(R u12 Z2258 12),Z7227,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3712⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5245,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R Z5801 u63 63) u127 127),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2623,Z7792,Z2623,Z2623⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1773 36),Z6746,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2850 u63 63),Z4584⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5018,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1073,Z1073⟩,⟨(R u57 Z2086 57),Z6978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3498⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1228,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1228,Z1228⟩,⟨(R Z2316 u46 46),Z7294,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3775⟩,⟨⟨Z660,Z5294,Z660,Z660⟩,⟨(R u62 Z1516 62),(R Z5840 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u36 Z2669 36),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z907,(R (R Z5389 u63 63) u127 127),Z907,Z907⟩,⟨(R u36 Z1832 36),Z6787,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4698⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5060,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1114,Z5544,Z1114,Z1114⟩,⟨(R (R Z2187 u105 105) u122 122),Z7069,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3568⟩,⟨⟨(R u12 Z452 12),Z5199,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1302 28),(R (R Z5737 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7520,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3824⟩,⟨⟨(R u7 Z710 7),(R Z5319 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1606,Z1606⟩,Z2699,Z4306⟩,⟨⟨Z958,Z5415,Z958,Z958⟩,⟨Z1909,Z6831,Z1909,Z1909⟩,(R u57 Z2939 57),(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,Z5083,Z287,Z287⟩,⟨(R u7 Z1146 7),Z5577,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7148,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3651⟩,⟨⟨(R u12 Z499 12),Z5226,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5768 u114 114),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R Z2503 u128 128),Z7652,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3863⟩,⟨⟨Z798,Z5343,Z798,Z798⟩,⟨(R u65 Z1689 65),Z6457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2767 u113 113) u125 125),Z4356⟩,⟨⟨(R u28 Z981 28),Z5438,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1962 104),Z6870,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z3092 u64 64),Z4945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23239 ok23239)
