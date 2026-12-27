import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s29864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116978478823964700) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 1080956277062680616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113263053914246) (lf 9150666042126304673878) (lf 113263053914246) (lf 113263053914246)) (node (lf 136905372803241) (lf 7305658333195195957270) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 80999653353768227677749252) (lf 12886007872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 100067638165556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 8191029983444245594120) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 936845484885409824) (lf 679987) (lf 679987))) (node (node (lf 99516339626131) (lf 774704904525938716) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074917) (lf 7527136373262611120182) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151126) (lf 8781559980984648679432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326235) (lf 7674737338654227218470) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 8264916056523206393896) (lf 4228128799) (lf 4228128799)) (node (lf 4094074909) (lf 9150503900445091135552) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 7231799298206673846292) (lf 6510338079) (lf 6510338079)) (lf 3408225))) (node (node (node (lf 1597579) (lf 1116985075625295912) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 7084369473998944649260) (lf 2751766537) (lf 2751766537)) (node (lf 5436383241) (lf 136347495743588) (lf 5436383241) (lf 5436383241)) (node (lf 130857723248842) (lf 7969849206241004863510) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 81605370723245044590002182) (lf 1080980467862077524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7822284277342989189172) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 1071931485487104008) (lf 7583965261) (lf 7583965261)) (node (lf 2040053) (lf 909835981346619424) (lf 2040053) (lf 2040053))) (node (node (lf 819742003734659206) (lf 6863008536317934354460) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 116560447045686) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 7231790286609372577804) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195179) (lf 8560199070791429079082) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 9150395800859894513704) (lf 6509830173) (lf 6509830173)) (node (lf 864796144299327662) (lf 1008911876358930496) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025212121) (lf 891794094777696276) (lf 123710025212121) (lf 123710025212121)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 954862086377865268) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 7822284272944942678060) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758980291) (lf 130849736343584) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 8560226081394077073430) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 123154362826848) (lf 1187857) (lf 1187857)) (node (lf 106114751783081) (lf 8265096207105371308084) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 7674593206973476683784) (lf 5839167571) (lf 5839167571)) (node (lf 136356019486902) (lf 7453232293481722200100) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 5972959241) (lf 8855274910680699322396) (lf 5972959241) (lf 5972959241)) (node (lf 532535) (lf 1008906378800791606) (lf 532535) (lf 532535)) (node (lf 8120901719) (lf 7969669056758351577100) (lf 8120901719) (lf 8120901719)) (node (lf 3277113) (lf 7674737355146901635140) (lf 3277113) (lf 3277113))) (node (node (lf 12013887651) (lf 7896071247040891846696) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 13691027532) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170596) (lf 7969786154746709934100) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3187075))) (node (node (node (lf 756683911430455428) (lf 1008906381149601846) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131661) (lf 8855401020266358947884) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 7231790284410349322248) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074417) (lf 7453277323980437848090) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812111379) (lf 6862945485923151052828) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 1008905279289163828) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311307530437) (lf 7453367386077380771848) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 8560181053094384680996) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 8265105201110486532124) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 864793389882146874) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 7231862344203410636812) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195211) (lf 8191327260602071187536) (lf 3195211) (lf 3195211))) (node (node (lf 99517413499013) (lf 954855486825070632) (lf 99517413499013) (lf 99517413499013)) (node (lf 6778626117) (lf 8855446078252865290324) (lf 6778626117) (lf 6778626117)) (node (lf 57731273498665) (lf 7453178242589612261398) (lf 57731273498665) (lf 57731273498665)) (lf 774704900767711243)))) (node (node (node (node (lf 548899) (lf 918826692020633640) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 6862999537914772619308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436399685) (lf 136354475212896) (lf 5436399685) (lf 5436399685)) (node (lf 16644907176) (lf 8560036930209727168534) (lf 16644907176) (lf 16644907176))) (node (node (lf 112711552966797) (lf 1116998270033264704) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 8855256909476329340980) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 7453178234893030866952) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 882809985133166624) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 6715425576528734748700) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 8265006136212335362102) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 8191327221019652587528) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277089) (lf 8560199068592405823526) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 9150359772062875484200) (lf 6375596059) (lf 6375596059)) (node (lf 4362592315) (lf 954868680964603968) (lf 4362592315) (lf 4362592315)) (node (lf 123710025162911) (lf 6051225691885624573972) (lf 123710025162911) (lf 123710025162911)) (lf 3375461))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 819749697026965548) (lf 7046766601) (lf 7046766601)) (node (lf 7047159889) (lf 134699301470216) (lf 7047159889) (lf 7047159889)) (node (lf 130857051963562) (lf 7305793441184017317910) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433745) (lf 1008923973335646294) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 864790091213045812) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 7231862342004387381256) (lf 132505178595533) (lf 132505178595533)) (node (lf 991351) (lf 936859778536783904) (lf 991351) (lf 991351))) (node (node (lf 7896026205551422750854) (lf 7896026204447548293148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 8855392018564662329398) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 7969660049559096819724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457325) (lf 7969849220534656024624) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820304) (lf 7896026211044618059816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 860289795624386718) (lf 105559962189888) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709958095064) (lf 6272631656766815633428) (lf 123709958095064) (lf 123709958095064)) (lf 3441009))) (node (node (node (lf 73735) (lf 98965107032116) (lf 73735) (lf 73735)) (node (lf 1044931881915941000) (lf 864785693300752428) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388921925) (lf 5682227753418909384712) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436039342) (lf 8781695096670051434518) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288473609) (lf 131950455947364) (lf 3288473609) (lf 3288473609)) (node (lf 97318390276241) (lf 9150539922645040398388) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134467) (lf 6494019600652427411464) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437736) (lf 7231889378995314442276) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10404098780955983101962) (lf 7896071240443822080028) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 991287) (lf 100062404050998) (lf 991287) (lf 991287)) (node (lf 66526963769429) (lf 6272586616372495335436) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309887) (lf 7969930296323065118788) (lf 3309887) (lf 3309887))) (node (node (lf 55528357437477) (lf 864783494277496872) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 1080976068271964236) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 7969876226739257507860) (lf 61029942616135) (lf 61029942616135)) (lf 3416479))) (node (node (node (lf 92368641532038) (lf 1080963975187660854) (lf 92368641532038) (lf 92368641532038)) (node (lf 11068316686594672508964) (lf 136350985551916) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8707854109071898132620) (lf 7969660047360073564168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057660081) (lf 8191327230915257237530) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 8264898035527627112476) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 98962892423220) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 8560172030501967134728) (lf 121510599237781) (lf 121510599237781)) (node (lf 3482023) (lf 7453250308979743342630) (lf 3482023) (lf 3482023))) (node (node (lf 10478020867438799912972) (lf 1008892085283848220) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 104466155454618) (lf 8855355991966666555450) (lf 104466155454618) (lf 104466155454618)) (node (lf 136354476007638) (lf 7969759128750899150860) (lf 136354476007638) (lf 136354476007638)) (lf 3375445)) (node (node (lf 810742502000967812) (lf 8265105207707556298792) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 1117009263874310228) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 882787994900365334) (lf 66527500754985) (lf 66527500754985)) (lf 819740903148535836)))) (node (node (node (node (lf 1204357) (lf 1008898684568207400) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 7896017206044386557996) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352519) (lf 16643981414) (lf 5973352519) (lf 5973352519)) (node (lf 16040960203) (lf 8191120063133374562326) (lf 16040960203) (lf 16040960203))) (node (node (lf 7527046286980976582794) (lf 112159246549068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 7822257255745224917044) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 855758700152094728) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 972881979022753824) (lf 1859795) (lf 1859795))) (node (node (lf 954848892909928580) (lf 7822230220953321111580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134152566636692) (lf 9150449851752004452406) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881943) (lf 5534689831825006821388) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211559) (lf 8560262118987189125158) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 7527082322370501181480) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 963875880219361344) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926440472734) (lf 7231817312605183361044) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506533))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 7527109346167288709164) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098593296452) (lf 1103463281961631756) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175177933) (lf 8560172038198548529174) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695883) (lf 1117010364392734806) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 7822338320538517733428) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 7969732104954111623176) (lf 132505178579089) (lf 132505178579089)) (node (lf 974951) (lf 1071971067906097184) (lf 974951) (lf 974951))) (node (node (lf 270359) (lf 8855256896282189807644) (lf 270359) (lf 270359)) (node (lf 1107986125593821334) (lf 963870382661222454) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 5682272791614206427148) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 8560199074089963962416) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 819747498003709992) (lf 2886000675) (lf 2886000675)) (node (lf 4362592289) (lf 1116998268758048832) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 8560027921910960783380) (lf 1859683) (lf 1859683)) (lf 3506547))) (node (node (node (lf 1122439) (lf 864791188308672523) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833034) (lf 7896161321232462676012) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1495239061920104516) (lf 6493884492663606050824) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 855768595756744730) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 131950724382822) (lf 9731940489) (lf 9731940489)) (node (lf 106114751733905) (lf 963869283149594676) (lf 106114751733905) (lf 106114751733905)) (node (lf 46734814781461) (lf 8560081958509419560968) (lf 46734814781461) (lf 46734814781461)) (node (lf 25502318652) (lf 7453277329477995986980) (lf 25502318652) (lf 25502318652))) (node (node (lf 102815008792731) (lf 8855301932278463594524) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120606761) (lf 1116992771199909942) (lf 8120606761) (lf 8120606761)) (node (lf 8120901717) (lf 7453178237092054122508) (lf 8120901717) (lf 8120901717)) (node (lf 3211591) (lf 8560262135479863541828) (lf 3211591) (lf 3211591))) (node (node (lf 88253503491431971867082756) (lf 7896125290236420390952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 8265105231896812109908) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 8560181044298291658772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539325))) (node (node (node (lf 352267) (lf 1116992771199516683) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1080958476085936172) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 675614713043927048) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367919390896) (lf 1044925280483049504) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161207443) (lf 6715389547731715719196) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1116991671688282164) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 7969885227341442498568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 7305766428382346068006) (lf 3211535) (lf 3211535))) (node (node (lf 86321998758028) (lf 1116978477548748828) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575931) (lf 9150539925943575281722) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 7453376395475658784780) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 88858040197222780681601030) (lf 136350717116456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 116561454579844) (lf 14362132566) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454227497) (lf 972859988789952534) (lf 62129454227497) (lf 62129454227497)) (lf 963856091493089308)))) (node (node (node (node (lf 1335431) (lf 92368305700904) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 810742497772208172) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973270537) (lf 1117015860944076896) (lf 5973270537) (lf 5973270537)) (node (lf 16040878283) (lf 7231979443291280621590) (lf 16040878283) (lf 16040878283))) (node (node (lf 647185) (lf 1008922873824018516) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 837768493582991412) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 936823494652723208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991349) (lf 909834881834975264) (lf 991349) (lf 991349))) (node (node (lf 5838659603) (lf 810733701544968220) (lf 5838659603) (lf 5838659603)) (node (lf 3691307031) (lf 918834386253217846) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 6124985642184786214924) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326247) (lf 7453376411968333201450) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 8264952085320225423400) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 12885721152) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 747678904554356756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424615))) (node (node (node (lf 11074084997) (lf 837768496066019380) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 837764095536480300) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486230763086635018) (lf 936831193717538838) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 7584211047) (lf 8560181045397803286550) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433759) (lf 835595) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 8855355988668131672116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080978823360118928) (lf 7010510420318724866056) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986667575) (lf 1044957166320730144) (lf 7986667575) (lf 7986667575))) (node (node (lf 270357) (lf 7822257242551085383708) (lf 270357) (lf 270357)) (node (lf 3691421737) (lf 12214632502) (lf 3691421737) (lf 3691421737)) (node (lf 5973401685) (lf 7231799293808627335180) (lf 5973401685) (lf 5973401685)) (node (lf 3424565) (lf 8560172060188781084734) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 837761896513224744) (lf 15235063971) (lf 15235063971)) (node (lf 12953567408) (lf 8855392030659290234956) (lf 12953567408) (lf 12953567408)) (node (lf 1859747) (lf 7453250299084138692628) (lf 1859747) (lf 1859747)) (lf 3424633))) (node (node (node (lf 1122313) (lf 963870381587218439) (lf 1122313) (lf 1122313)) (node (lf 12550758563) (lf 8855392013067104190508) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323595) (lf 5534689829625983565832) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792259289136) (lf 7453223280784909303834) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14026940553) (lf 1117024658312331376) (lf 14026940553) (lf 14026940553)) (node (lf 7084346957107568115856) (lf 12080414772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 102762974708232082422267924) (lf 7674701293364533772296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 210014640652382) (lf 7305793448880598712356) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 837756402579759242) (lf 954848889755303964) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 991297) (lf 7896071256936496496698) (lf 991297) (lf 991297)) (node (lf 991321) (lf 855760899175350284) (lf 991321) (lf 991321)) (node (lf 3408201) (lf 8191327255104513048646) (lf 3408201) (lf 3408201))) (node (node (lf 99517413499043) (lf 9150503887250951602216) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235375299) (lf 9150548947436481200212) (lf 15235375299) (lf 15235375299)) (node (lf 1908841) (lf 8560262109091584475156) (lf 1908841) (lf 1908841)) (lf 3441023))) (node (node (node (lf 1400971) (lf 12483387450) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 7084369478396991160372) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 1044926379994693664) (lf 974931) (lf 974931))) (node (node (lf 3557007381) (lf 7822194192156302082076) (lf 3557007381) (lf 3557007381)) (node (lf 12282388627) (lf 837769592960401462) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 7674755336560062316552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 8560145025396877279270) (lf 3326223) (lf 3326223))) (node (node (lf 120956816359564) (lf 6862963506918730334248) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575925) (lf 1116994970223165498) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 8191327223218675843084) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3490135)) (node (node (lf 88859811120685952352403462) (lf 9150593959243499175976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912925767) (lf 117654590095446) (lf 6912925767) (lf 6912925767)) (node (lf 8121098345) (lf 6272631657866327261206) (lf 8121098345) (lf 8121098345)) (lf 85770967498780))))) (node (node (node (node (node (lf 286725) (lf 810740300963545128) (lf 286725) (lf 286725)) (node (lf 783718705347707014) (lf 1116985074618515496) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 117661100425350) (lf 15033204832) (lf 117661100425350) (lf 117661100425350)) (node (lf 16644964585) (lf 7453232285785140805654) (lf 16644964585) (lf 16644964585))) (node (node (lf 112710479126669) (lf 1008911876090232839) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 8264961099116549947444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 8559964864919107715080) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 972874282441244704) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670547) (lf 774704904660156444) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074901) (lf 7822284278442500816950) (lf 4094074901) (lf 4094074901)) (node (lf 103367511405016791359471638) (lf 7969930263337716285448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3440925) (lf 8191246172719034187814) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 774711501595705384) (lf 6375612447) (lf 6375612447)) (node (lf 4094009373) (lf 7896161332227578953792) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 7305586274501646270484) (lf 6376054815) (lf 6376054815)) (lf 3440993))) (node (node (node (lf 1335443) (lf 1116985075893731368) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 7896026213243641315372) (lf 7046766629) (lf 7046766629)) (node (lf 7047159877) (lf 1117024657037197412) (lf 7047159877) (lf 7047159877)) (node (lf 130857723248810) (lf 8191210135125922136086) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187979) (lf 1117009264881107028) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 7896071253637961613364) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 6125057697579801018376) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007253) (lf 936857579513495584) (lf 2007253) (lf 2007253))) (node (node (lf 963857191810515078) (lf 7084369465202851627036) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 7305577262904345001996) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244331) (lf 8781559999676346351658) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 6863008542915004121128) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299327646) (lf 1008911876493148224) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025179345) (lf 909808493555613716) (lf 123710025179345) (lf 123710025179345)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 963869285364187188) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915957412) (lf 7896071249239915102252) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893198019) (lf 936839989810561062) (lf 13893198019) (lf 13893198019)) (node (lf 13503521126143398363182) (lf 8191327228716233981974) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731789) (lf 123154362843232) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849705) (lf 954862083760619572) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 8191102041038283653128) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7674593222366639472676) (lf 2039929) (lf 2039929))) (node (node (lf 729121) (lf 9150422815860589019164) (lf 729121) (lf 729121)) (node (lf 8120705079) (lf 1008906378935009334) (lf 8120705079) (lf 8120705079)) (node (lf 729175) (lf 8559964867118130970636) (lf 729175) (lf 729175)) (node (lf 3211583) (lf 7969885260326791331908) (lf 3211583) (lf 3211583))) (node (node (lf 15235113123) (lf 105564391079976) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 107598678058756990325784612) (lf 7305793440084505690132) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3219847))) (node (node (node (lf 79174032212100) (lf 100064618643510) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 7305577260705321746440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191877809) (lf 7453340374375221149722) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 7084306414808068325404) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 1008905279423381556) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 119311307530389) (lf 7674728314962298044424) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293443) (lf 7969930278730879074340) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 8855301948771138011194) (lf 105015911276699) (lf 105015911276699)) (node (lf 123159866687700) (lf 7969732107153134878732) (lf 123159866687700) (lf 123159866687700)) (node (lf 3342667) (lf 8560262142076933308496) (lf 3342667) (lf 3342667))) (node (node (lf 810742502202319010) (lf 8855392010868080934952) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6778691653) (lf 9150593983432754987092) (lf 6778691653) (lf 6778691653)) (node (lf 66528037642343) (lf 8191048005539336503318) (lf 66528037642343) (lf 66528037642343)) (lf 774704907143184412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954855489039663144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 7084360466799689891884) (lf 1384489) (lf 1384489)) (node (lf 5973270597) (lf 835684) (lf 5973270597) (lf 5973270597)) (node (lf 136355549880488) (lf 6494019608349008805910) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 6346382602072256233604) (lf 954875280248963148) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 9150404814656219037748) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 738665108095631368) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 891817184522125344) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 6862999529118679597084) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751396) (lf 864791190724673590) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748119) (lf 8560262102494514708488) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195173) (lf 8191291208715307974694) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 6715425583125804515368) (lf 4228112407) (lf 4228112407)) (node (lf 4362592311) (lf 8855392024062220468288) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340878) (lf 6125012668180596998164) (lf 123160269340878) (lf 123160269340878)) (lf 3391845))) (node (node (node (lf 1089541) (lf 864785690750451719) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 8855256905078282829868) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 5973352457) (lf 1103472077786349576) (lf 5973352457) (lf 5973352457)) (node (lf 1974509) (lf 7453367393773962166294) (lf 1974509) (lf 1974509))) (node (node (lf 1695889) (lf 117656804687958) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 864790091347263540) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 7305649318299359805448) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 972888576092618784) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780949) (lf 8264961085922410414108) (lf 2214780949) (lf 2214780949)) (node (lf 855784546461073558) (lf 9150539923744552026166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076770979996205891734) (lf 8191020978444014092300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522861) (lf 7453376415266868084784) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 100066832859176) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1080969471202197568) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 6493992585651732906004) (lf 123709958095056) (lf 123709958095056)) (lf 3457393))) (node (node (node (lf 188423) (lf 1116991672695062580) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 8855301941074556616748) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 630578716770140168) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 738675003700281370) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 136348502524004) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 117659824472116) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 7453250292487068925960) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 7453250307880231714852) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10404224882845128286218) (lf 8265006121918684200988) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 532533) (lf 1080963973644058678) (lf 532533) (lf 532533)) (node (lf 6510288981) (lf 7010456379322219577356) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 8855301938875533361192) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 1117004865827799116) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 8191237155624174780436) (lf 61029942616103) (lf 61029942616103)) (lf 3441021))) (node (node (node (lf 92368641532036) (lf 1080963975456096310) (lf 92368641532036) (lf 92368641532036)) (node (lf 11068316684945203691532) (lf 1008900881242652716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 8191020976244990836744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789224625) (lf 747687700647411744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 756690506016423964) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1080962874132430900) (lf 3557187619) (lf 3557187619)) (node (lf 119311307415701) (lf 8781532959386884407304) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 7453277330577507614758) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 8855446047466539712540) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 116560715481146) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354476007636) (lf 7453277316283856453644) (lf 136354476007636) (lf 136354476007636)) (lf 3391829)) (node (node (lf 810742502202318980) (lf 963862686079828008) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 116561924366530) (lf 1117009263874326612) (lf 116561924366530) (lf 116561924366530)) (node (lf 7047274537) (lf 891795194289324054) (lf 7047274537) (lf 7047274537)) (lf 918820095219302428)))) (node (node (node (node (lf 1335429) (lf 92368037249064) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 98967589650476) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094343) (lf 136355548954736) (lf 7047094343) (lf 7047094343)) (node (lf 16040960171) (lf 7010555464011580047382) (lf 16040960171) (lf 16040960171))) (node (node (lf 7527046286980775231620) (lf 112159514984524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 882780298318970888) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 1044939574134423584) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519248530) (lf 7896017197248293535772) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 5682263784414951669772) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227943) (lf 7453277332776530870314) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 7822230227550390878248) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405495) (lf 8855401031261475225664) (lf 106115691405495) (lf 106115691405495)) (node (lf 122609909481630) (lf 7305604288900155785236) (lf 122609909481630) (lf 122609909481630)) (lf 3539301))) (node (node (node (lf 2483134469) (lf 94567328940076) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 7822257251347178405932) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101532535097922191368) (lf 76973665943564) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16175177901) (lf 7674737329858134196246) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (node (lf 62125695672361) (lf 7896125296833490157620) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 8191093033839028895752) (lf 132506252353681) (lf 132506252353681)) (node (lf 974935) (lf 999917870841004064) (lf 974935) (lf 974935))) (node (node (lf 188425) (lf 9150404801462079504412) (lf 188425) (lf 188425)) (node (lf 1107989974220062870) (lf 8855401025763917086774) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 6051207673089068548108) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260721) (lf 8560262124484747264048) (lf 3260721) (lf 3260721))) (node (node (lf 11208532131) (lf 8855256902879259574312) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 9150666030031676768320) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7453232284685629177876) (lf 6913040483) (lf 6913040483)) (lf 3252619))) (node (node (node (lf 1237127) (lf 864791193341919286) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 8265096202707324796972) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495239061920104460) (lf 7231754255613330292744) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 882790193923620890) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 136348502524006) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607913) (lf 8855401024664405458996) (lf 132504104607913) (lf 132504104607913)) (node (lf 48933972254741) (lf 7231979435594699227144) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 7674638258362913259556) (lf 1941725) (lf 1941725))) (node (node (lf 102814874558611) (lf 9150449837458353291292) (lf 102814874558611) (lf 102814874558611)) (node (lf 991285) (lf 9150666024534118629430) (lf 991285) (lf 991285)) (node (lf 8120967257) (lf 738667307118886924) (lf 8120967257) (lf 8120967257)) (node (lf 3227975) (lf 7969930297422576746566) (lf 3227975) (lf 3227975))) (node (node (lf 88255274378863047984037892) (lf 8265060171711282511912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 963886875201421396) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 7674755343157132083220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359103))) (node (node (node (lf 614411) (lf 1116992772475125814) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 1116987273641771052) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 6124994647185017716744) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367650955440) (lf 765703198936973344) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013756563) (lf 6862963500321660567580) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9150666023434607001652) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 8191246156226359771144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 7453340380972290916390) (lf 3244303) (lf 3244303))) (node (node (lf 120956816408724) (lf 9150666010240467468316) (lf 120956816408724) (lf 120956816408724)) (node (lf 4094124085) (lf 963872581684478010) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 7674755338759085572108) (lf 14832804045) (lf 14832804045)) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 1008898682219397160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 954875284410613892) (lf 131955757547606) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032805) (lf 999881586956828694) (lf 8121032805) (lf 8121032805)) (lf 1008892087766876188)))) (node (node (node (node (lf 1597575) (lf 1080956277062172679) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 8855247897879028072492) (lf 2751782921) (lf 2751782921)) (node (lf 7047012361) (lf 1117015860944093280) (lf 7047012361) (lf 7047012361)) (node (lf 16040878251) (lf 7305766419586253045782) (lf 16040878251) (lf 16040878251))) (node (node (lf 385055) (lf 116557293060180) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 8855274923874838855732) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 972852292208558088) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 936856480001851424) (lf 958565) (lf 958565))) (node (node (lf 5838921751) (lf 810733701679185948) (lf 5838921751) (lf 5838921751)) (node (lf 34638307581975) (lf 918834386387435574) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 6272559594774731063308) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424553) (lf 7674755355251759988778) (lf 3424553) (lf 3424553))) (node (node (lf 999903581552459926) (lf 810740298614734888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691372703) (lf 12885737536) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 765693303332274196) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457383))) (node (node (node (lf 13221568645) (lf 864790093561856052) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 8855274919476792344620) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486230763019452426) (lf 134701180551200) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129856897103) (lf 7674755344256643710998) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 1138790) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 9150503893848021368884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898670224) (lf 7231871349203642138632) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130775) (lf 1071984262045827104) (lf 16712130775) (lf 16712130775))) (node (node (lf 172041) (lf 7896044218846057807900) (lf 172041) (lf 172041)) (node (lf 450613) (lf 12214648886) (lf 450613) (lf 450613)) (node (lf 6510288983) (lf 7305586270103599759372) (lf 6510288983) (lf 6510288983)) (node (lf 3473717) (lf 7674737351848366751806) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 9150422822457658785832) (lf 11476983971) (lf 11476983971)) (node (lf 1581246) (lf 9150539935839179931724) (lf 1581246) (lf 1581246)) (node (lf 55531981545509) (lf 7969759133148945661972) (lf 55531981545509) (lf 55531981545509)) (lf 3449251))) (node (node (node (lf 139273) (lf 963870384875814966) (lf 139273) (lf 139273)) (node (lf 6862972516324592599178) (lf 9150539918246993887276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 5682263782215928414216) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107217) (lf 7453232287984164061210) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14027202705) (lf 6346436651858344083484) (lf 14027202705) (lf 14027202705)) (node (lf 8855301943827497320616) (lf 12080431156) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12544308434414017740820) (lf 7969849198544423469064) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652350) (lf 7674728330355460833316) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 837755303000948874) (lf 8855392004271011168284) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 991273) (lf 105565599039546) (lf 991273) (lf 991273)) (node (lf 123709622509781) (lf 882782497342226444) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424585) (lf 8560262136579375169606) (lf 3424585) (lf 3424585))) (node (node (lf 99517413531813) (lf 116559507521576) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 136353669906516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 8781695095570539806740) (lf 62129454243941) (lf 62129454243941)) (lf 3473791))) (node (node (node (lf 1663115) (lf 1116994971498381370) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 7527091336166825705524) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 7453160220494521352200) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 909820588183601184) (lf 974899) (lf 974899))) (node (node (lf 5704491029) (lf 7895981168451274506268) (lf 5704491029) (lf 5704491029)) (node (lf 12550824099) (lf 837769593094619190) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 7969903241739952013320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 7305793449980110340134) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 7084324435803647606824) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 7822338327135587500096) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 8560262104693537964044) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 96218610196643) (lf 92365822656552) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821735768159698950) (lf 1080981565830103126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 6493992586751244533782) (lf 66528037642281) (lf 66528037642281)) (lf 1080949681536499740))))) (node (node (node (node (node (lf 286731) (lf 819747500218302504) (lf 286731) (lf 286731)) (node (lf 819747502366670982) (lf 9150666016837537234984) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117661570228358) (lf 15033221216) (lf 117661570228358) (lf 117661570228358)) (node (lf 136355549880488) (lf 7969741119849947774998) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 112711552868493) (lf 105562445217856) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 819754094939258932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 8781325793804024987656) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 1044931877552914464) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 7896071254737473241142) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 8191291192222633558024) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490077) (lf 7969903258232626429990) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 774711501729923112) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 7674521155976508391444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490145))) (node (node (node (lf 1597587) (lf 810742500255236140) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 100067101294636) (lf 3288670217) (lf 3288670217)) (node (lf 5973254153) (lf 1117024657037197414) (lf 5973254153) (lf 5973254153)) (node (lf 130857723052202) (lf 8560145016600784257046) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 105565196386356) (lf 12819226795) (lf 12819226795)) (node (lf 7584096337) (lf 6272631650169745866760) (lf 7584096337) (lf 7584096337)) (node (lf 2007221) (lf 1044943972181000224) (lf 2007221) (lf 2007221))) (node (node (lf 963870385950048390) (lf 7527091322972686172188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 954863183272247350) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 7453151215494289850380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260715) (lf 8560262121186212380714) (lf 3260715) (lf 3260715))) (node (node (lf 6509830161) (lf 7084369471799921393704) (lf 6509830161) (lf 6509830161)) (node (lf 864796144299262110) (lf 8855446067257749012544) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 972858889278324756) (lf 123709890961617) (lf 123709890961617)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 963869285632622644) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 8265006130714777223212) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 927853687049044106) (lf 999907976779907142) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175194319) (lf 8560262110191096102934) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 954862083894837300) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 8560036922513145774088) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 8191102056431446442020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 729097) (lf 7527136358968959959068) (lf 729097) (lf 729097)) (node (lf 450601) (lf 8855446061760190873654) (lf 450601) (lf 450601)) (node (lf 8120901719) (lf 6051225687487578062860) (lf 8120901719) (lf 8120901719)) (node (lf 3244351) (lf 8191246189211708604484) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 8265006128515753967656) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 9150593979034708475980) (lf 5033730115) (lf 5033730115)) (node (lf 13134604253569890156580) (lf 7453367392674450538516) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375485))) (node (node (node (lf 756683911430455428) (lf 100064618659894) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350181) (lf 11543543852) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 7453151213295266594824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856721) (lf 7969903251635556663322) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 7822176177757792567324) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 7969876220142187741192) (lf 121510330785989) (lf 121510330785989)) (node (lf 3318163) (lf 8560289139485441769508) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 10469818396) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570708) (lf 7453232280287582666764) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391821) (lf 8781650092559614853200) (lf 3391821) (lf 3391821))) (node (node (lf 774711505958748292) (lf 9150539916047970631720) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042086981) (lf 116555078467668) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161895) (lf 747680004065984534) (lf 7584161895) (lf 7584161895)) (lf 810733703893778460)))) (node (node (node (node (lf 1106053) (lf 963862688294420520) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 7527082324569524437036) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047012421) (lf 16107044964) (lf 7047012421) (lf 7047012421)) (node (lf 136355549880488) (lf 7453250300183650320406) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7526974222789667537028) (lf 954875280517398604) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 7084387492795500675124) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 747672307484590088) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 909831583300042784) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 7084360458003596869660) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751380) (lf 864791190858891318) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110881991) (lf 8781623031379431981064) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227941) (lf 8560226090190170095654) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 6862999535715749363752) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 9150539929242110165056) (lf 4228341815) (lf 4228341815)) (node (lf 123160269340830) (lf 6272586620770541846548) (lf 123160269340830) (lf 123160269340830)) (lf 3424613))) (node (node (node (lf 872488965) (lf 918828891312324652) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 9150404810258172526636) (lf 97318121824421) (lf 97318121824421)) (node (lf 7047094281) (lf 1103492968507588616) (lf 7047094281) (lf 7047094281)) (node (lf 1941709) (lf 7674728322658879438870) (lf 1941709) (lf 1941709))) (node (node (lf 1302667) (lf 117656804704342) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 8855301945472603127860) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 7453223270889304653832) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147479) (lf 999910174259494944) (lf 8121147479) (lf 8121147479))) (node (node (lf 188437) (lf 819740900799725596) (lf 188437) (lf 188437)) (node (lf 1107989974220161190) (lf 8265105215404137693238) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061472918) (lf 8559955859918876213260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178801) (lf 7969903263730184568880) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 8264961092519480180776) (lf 2617548835) (lf 2617548835)) (node (lf 4362592317) (lf 1116998268758032448) (lf 4362592317) (lf 4362592317)) (node (lf 123709958062288) (lf 7231862348601457147924) (lf 123709958062288) (lf 123709958062288)) (lf 3482023))) (node (node (node (lf 319495) (lf 1116991672963498036) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 9150449846254446313516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 6051162634893771505672) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 747682203089240090) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436088337) (lf 136348770959460) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 8265105214304626065460) (lf 106114751766673) (lf 106114751766673)) (node (lf 963886882651390098) (lf 8781415865796572561416) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1121531563521933528) (lf 7969759141945038684196) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10404224882845061103626) (lf 864776897073512476) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120705077) (lf 1116992771199893558) (lf 8120705077) (lf 8120705077)) (node (lf 8120901717) (lf 7231817308207136849932) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 9150449844055423057960) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1117004865827815500) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7674737328758622568468) (lf 57731273252903) (lf 57731273252903)) (lf 3473789))) (node (node (node (lf 106507) (lf 1116992771199516679) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 94564845912108) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 8559955857719852957704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919587536) (lf 792723697592205344) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403111059) (lf 9150341751067296202780) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 1116991671688265780) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 7453376393276635529224) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 8191147093527231856678) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 9150593952646429409308) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816283967642) (lf 8265096210403906191418) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305045) (lf 7969786150348663422988) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 1368103) (lf 9150548923247225389096) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 9150666041026793046100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66528037642341) (lf 909809593067241494) (lf 66528037642341) (lf 66528037642341)) (lf 954848891969896476)))) (node (node (node (node (lf 1597573) (lf 92368305684520) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 8264952087519248678956) (lf 3288670247) (lf 3288670247)) (node (lf 5436399625) (lf 123152148234336) (lf 5436399625) (lf 5436399625)) (node (lf 15906660523) (lf 7453277321781414592534) (lf 15906660523) (lf 15906660523))) (node (node (lf 253969) (lf 1117004866834595916) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 8264979113515059462196) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 891787497707929608) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 1071961172301299744) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 98966515908636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309031) (lf 7896125297933001785398) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 666609712812425228) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260711) (lf 7969786166841337839658) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 7896017203845363302440) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 9150548936441364922432) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 7453178241490100633620) (lf 1843297) (lf 1843297)) (lf 3359079))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 8264979109117012951084) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532535098593296392) (lf 1103509461987557396) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 15906480301) (lf 7969885235038023893014) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 918833286741590068) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670284) (lf 8560027915313891016712) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974903) (lf 1044953867785797664) (lf 974903) (lf 974903))) (node (node (lf 729111) (lf 7084387479601361141788) (lf 729111) (lf 729111)) (node (lf 9076653868811560468630) (lf 9150548930943806783542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 6272568601973985820684) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 7305793463174249873470) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 9150404808059149271080) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 954875277900152908) (lf 4362477601) (lf 4362477601)) (node (lf 6778806339) (lf 6494019607249497178132) (lf 6778806339) (lf 6778806339)) (lf 3375481))) (node (node (node (lf 1368199) (lf 918834388602028086) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 954857685714108460) (lf 12550774955) (lf 12550774955)) (node (lf 1495239061920055308) (lf 7453115184498247565320) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792662138960) (lf 891797393312579610) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14026940557) (lf 136348770959462) (lf 14026940557) (lf 14026940557)) (node (lf 132503030800529) (lf 9150548929844295155764) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308436063486623812) (lf 7305766411889671651336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16376496348) (lf 7969786163542802956324) (lf 16376496348) (lf 16376496348))) (node (node (lf 6862900449933387776138) (lf 8265060165114212745244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 532521) (lf 7527136375461634375738) (lf 532521) (lf 532521)) (node (lf 794713) (lf 747674506507845644) (lf 794713) (lf 794713)) (node (lf 3293511) (lf 8191291226307494019142) (lf 3293511) (lf 3293511))) (node (node (lf 95119098552483) (lf 918826689671823400) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235342531) (lf 963886875335639124) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 8781559987581718446100) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3383707))) (node (node (node (lf 1155211) (lf 864793387331960839) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 9150666019036560490540) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 7010438362724686807048) (lf 6376005711) (lf 6376005711)) (node (lf 1085497268139327664) (lf 882796790993436704) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7748434236364146507923) (lf 7084324429206577840156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 7084387493895012302902) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 8560181037701221892104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 7969849215037097885734) (lf 3260687) (lf 3260687))) (node (node (lf 120956816408716) (lf 6641602578033813061672) (lf 120956816408716) (lf 120956816408716)) (node (lf 4094124077) (lf 136351925076026) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 7969903243938975268876) (lf 14832803997) (lf 14832803997)) (lf 3408215)) (node (node (lf 88859811120682653817520134) (lf 1008898682353614888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 116561924366468) (lf 136353804124246) (lf 116561924366468) (lf 116561924366468)) (node (lf 66527500738601) (lf 1044917583901622294) (lf 66527500738601) (lf 66527500738601)) (lf 85770967482396)))) (node (node (node (node (lf 1204363) (lf 1080956277062172683) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 9150395803058917769260) (lf 7046766631) (lf 7046766631)) (node (lf 5973352517) (lf 9150666047623862812768) (lf 5973352517) (lf 5973352517)) (node (lf 16040681643) (lf 7453340372176197894166) (lf 16040681643) (lf 16040681643))) (node (node (lf 647199) (lf 116557561495636) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 999873890375434248) (lf 62128917192783) (lf 62128917192783)) (node (lf 958549) (lf 1044942872669356064) (lf 958549) (lf 958549))) (node (node (lf 118209782145171) (lf 8855247889082935050268) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 8855355989767643299894) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 6493920523659648335884) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522857) (lf 7969903260431649685546) (lf 3522857) (lf 3522857))) (node (node (lf 2214830097) (lf 810740298748952616) (lf 2214830097) (lf 2214830097)) (node (lf 105015911309487) (lf 131954281152576) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 855765297221861396) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506535))) (node (node (node (lf 10000375941) (lf 864790093830291508) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 9150422824656682041388) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813212455107) (lf 114357061681184) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584211023) (lf 7969930271034297679894) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695919) (lf 16644104312) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 7896161325630509187124) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898653840) (lf 7305658325498614562824) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130743) (lf 6494001601647080685604) (lf 16712130743) (lf 16712130743))) (node (node (lf 729109) (lf 8264979100320919928860) (lf 729109) (lf 729109)) (node (lf 8120623157) (lf 131953610063926) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769431) (lf 7453160222693544607756) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522869) (lf 8560181067388035842110) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 7527136365566029725736) (lf 12013854883) (lf 12013854883)) (node (lf 12953567408) (lf 8265105227498765598796) (lf 12953567408) (lf 12953567408)) (node (lf 57731139018789) (lf 7231916391796985692180) (lf 57731139018789) (lf 57731139018789)) (lf 3473785))) (node (node (node (lf 335881) (lf 963870381587218443) (lf 335881) (lf 335881)) (node (lf 1417261) (lf 963864884968865836) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 666607513789169672) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192107185) (lf 8191102050933888303130) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 936845489248239752) (lf 6641584557038233780252) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8855234388183685070992) (lf 131953475846196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308436063486509076) (lf 8560145008904202862600) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014640521278) (lf 7674737337554715590692) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 837756402512576650) (lf 9150539909450900865052) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308769138041061416) (lf 8265006138411358617658) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 136903762043093) (lf 891789696731185164) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457353) (lf 8781623065464292442182) (lf 3457353) (lf 3457353))) (node (node (lf 95119098552453) (lf 8265096200508301541416) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1008922871475208276) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 693636808134836246) (lf 66527500755045) (lf 66527500755045)) (lf 3506559))) (node (node (node (lf 1155085) (lf 954868679756480519) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 7822239241346715402292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 7674521149379438624776) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 855780690384781344) (lf 811091) (lf 811091))) (node (node (lf 5704687637) (lf 94568469331996) (lf 5704687637) (lf 5704687637)) (node (lf 12550824083) (lf 8855274924974350483510) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 8191264170624869285896) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 7674728331454972461094) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 7527046293573482151976) (lf 2214846491) (lf 2214846491)) (node (lf 4362575901) (lf 7896125303430559924288) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 5682272796012252938260) (lf 6510338135) (lf 6510338135)) (lf 3318163)) (node (node (lf 100616656707747) (lf 1080956277062664232) (lf 100616656707747) (lf 100616656707747)) (node (lf 118211393151171) (lf 1117010363385938006) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161833) (lf 7010501420816051503126) (lf 7584161833) (lf 7584161833)) (lf 1080949681804935196))))) (node (node (node (node (node (lf 286739) (lf 864783496492089384) (lf 286739) (lf 286739)) (node (lf 819750800968704134) (lf 6715425585324827770924) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 963883583311200390) (lf 131956428636256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16108036264) (lf 8191102048734865047574) (lf 16108036264) (lf 16108036264))) (node (node (lf 95118293049477) (lf 1080969471201902599) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 819754095073476660) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 693629111553441800) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 1071953475719790624) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 9150359765465805717532) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 105565330604086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 8560226073697495678984) (lf 122610110882003) (lf 122610110882003)) (node (lf 3522845) (lf 8191264187117543702566) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 8855211866882985787432) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 954868680830386240) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162959) (lf 8191029990041315360788) (lf 123710025162959) (lf 123710025162959)) (lf 3514795))) (node (node (node (lf 1597603) (lf 819749699241558060) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 819749696892747820) (lf 7046832169) (lf 7046832169)) (node (lf 7046995977) (lf 1103464381204840456) (lf 7046995977) (lf 7046995977)) (node (lf 129757540335786) (lf 8781505945485701529622) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302673) (lf 14362435670) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8265006135112823734324) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 6493992579054663139336) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 1071965570347876384) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851398) (lf 7822239228152575868956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322647) (lf 954863183406465078) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 7674512144379207122956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309867) (lf 7453340386469849055280) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 7527091329569755938856) (lf 6510092321) (lf 6510092321)) (node (lf 864796144030826654) (lf 9150593972437638709312) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 999880487445200916) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 98965375451188) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915957384) (lf 864785693166534700) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 8560289131788860375062) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 9060532324) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766697) (lf 8855392017465150701620) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 8781397851398063046664) (lf 14295916691) (lf 14295916691)) (node (lf 136905775456473) (lf 8560036937906308562980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85231410240267290920763402) (lf 7822284264148849655836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623145) (lf 9150593966940080570422) (lf 8120623145) (lf 8120623145)) (node (lf 6510288981) (lf 6125012663782550487052) (lf 6510288981) (lf 6510288981)) (node (lf 3277119) (lf 8560181070686570725444) (lf 3277119) (lf 3277119))) (node (node (lf 29140078370853) (lf 864783494143279144) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 112157031956556) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219358924836) (lf 7674728321559367811092) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3391869))) (node (node (node (lf 92368171745412) (lf 100064887095350) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055082509) (lf 11543560236) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7674512142180183867400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856689) (lf 8191264180520473935898) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 8191237149027105013768) (lf 121510599237829) (lf 121510599237829)) (node (lf 3416479) (lf 8781695104366632828964) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 1008892085149630492) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454634) (lf 7822338323837052616762) (lf 104466155454634) (lf 104466155454634)) (node (lf 136354006221012) (lf 7453250294686092181516) (lf 136354006221012) (lf 136354006221012)) (node (lf 3457357) (lf 8560289168072744091736) (lf 3457357) (lf 3457357))) (node (node (lf 810740302977712260) (lf 117659019165736) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747289283) (lf 1080980466318475348) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032807) (lf 855766396733489174) (lf 8121032807) (lf 8121032807)) (lf 810733704162213916)))) (node (node (node (node (lf 1138821) (lf 11275427880) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 7822230229749414133804) (lf 2751782949) (lf 2751782949)) (node (lf 4765294601) (lf 16643981412) (lf 4765294601) (lf 4765294601)) (node (lf 16040960227) (lf 7969759134248457289750) (lf 16040960227) (lf 16040960227))) (node (node (lf 7527046280383705464964) (lf 13691347020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 7527109350565335220276) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 792708304429383688) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 936853181466918944) (lf 2023603) (lf 2023603))) (node (node (lf 810733704834072708) (lf 7527082315773431414812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 8855301946572114755638) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653084887) (lf 8560289124092278980616) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162407) (lf 8191327237512327004198) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 7084360464600666636328) (lf 10671579287) (lf 10671579287)) (node (lf 4228341807) (lf 963875880085143616) (lf 4228341807) (lf 4228341807)) (node (lf 123160269275294) (lf 7010456383720266088468) (lf 123160269275294) (lf 123160269275294)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 7084387488397454164012) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047159817) (lf 1103509461182251016) (lf 7047159817) (lf 7047159817)) (node (lf 1941677) (lf 7969876227838769135638) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 1080981567373705302) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 9150449850652492824628) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 7674584199774221926408) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 1044949469739221024) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780937) (lf 819740900933943324) (lf 2214780937) (lf 2214780937)) (node (lf 1107989974220161174) (lf 963870382527004726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 8781316788803793485836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211569) (lf 8191264192615101841456) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 819747497869492264) (lf 2885984291) (lf 2885984291)) (node (lf 4362592305) (lf 1080969471202213952) (lf 4362592305) (lf 4362592305)) (node (lf 123709823844560) (lf 7453223277486374420500) (lf 123709823844560) (lf 123709823844560)) (lf 3506545))) (node (node (node (lf 581639) (lf 864791188308672519) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 9150503889449974857772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 6272523563778688778248) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 765696601867157530) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219409) (lf 131950455947366) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 963869283015376948) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 7453277314084833198088) (lf 1744981) (lf 1744981)) (node (lf 136905574121688) (lf 7231916400593078714404) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 87421711769747) (lf 864776897207730204) (lf 87421711769747) (lf 87421711769747)) (node (lf 434217) (lf 1080963973644075062) (lf 434217) (lf 434217)) (node (lf 729173) (lf 7305604284502109274124) (lf 729173) (lf 729173)) (node (lf 3162439) (lf 8191327254005001420868) (lf 3162439) (lf 3162439))) (node (node (lf 55528357404677) (lf 7822338313941447966760) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235326147) (lf 9150666036628746534988) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 7969885233938512265236) (lf 61029808136231) (lf 61029808136231)) (lf 3506557))) (node (node (node (lf 221195) (lf 1116992772206690358) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 1116987273641754668) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 5682272789415183171592) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587504) (lf 909817289648668704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 6641602571436743295004) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 1080962874132447284) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 7674737322161552801800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 8560081975002093977638) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 1080949679992897564) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 954865382429720634) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 7453340366678639755276) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 56628540153895) (lf 11275108392) (lf 56628540153895) (lf 56628540153895)) (node (lf 112163408068740) (lf 14362116182) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584161893) (lf 936831191234117654) (lf 7584161893) (lf 7584161893)) (lf 954848892238331932)))) (node (node (node (node (lf 1204359) (lf 92368037265448) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 810742497637990444) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159879) (lf 1080987063388242016) (lf 7047159879) (lf 7047159879)) (node (lf 15906463915) (lf 7969786155846221561878) (lf 15906463915) (lf 15906463915))) (node (node (lf 385041) (lf 14228217940) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 837768493448773684) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 909801896485847048) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 891820483057057824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087519248516) (lf 8264952078723155656732) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228309015) (lf 8265060179407863906358) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415255) (lf 6051198665889813790732) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309863) (lf 7453340383171314171946) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 123158187999296) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 738671705165398036) (lf 53332689952801) (lf 53332689952801)) (lf 3408231))) (node (node (node (lf 10000343173) (lf 819754097288069172) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 837764095402262572) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098593280008) (lf 134700240994326) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1957999) (lf 8191246163922941165590) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 1138788) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 918833286875807796) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322190992) (lf 6494001586253917896712) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 1071975465952673824) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214764553) (lf 7527109337371195686940) (lf 2214764553) (lf 2214764553)) (node (lf 4362526773) (lf 123157516910646) (lf 4362526773) (lf 4362526773)) (node (lf 66526426882133) (lf 6493929530858903093260) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 7674728344649111994430) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 7084387486198430908456) (lf 12013838499) (lf 12013838499)) (node (lf 12953567408) (lf 954875278034370636) (lf 12953567408) (lf 12953567408)) (node (lf 1859779) (lf 7231889370199221420052) (lf 1859779) (lf 1859779)) (lf 3408249))) (node (node (node (lf 1630343) (lf 954863185621057590) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 954857685848326188) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 7674476113383164837896) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138928) (lf 909811792090497050) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879456905) (lf 1117024658043895920) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 123157382692916) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486623764) (lf 7453340364479616499720) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7449862207) (lf 8560081973902582349860) (lf 7449862207) (lf 7449862207))) (node (node (lf 711654513434574986) (lf 954848889621086236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8120705065) (lf 7822284280641524072506) (lf 8120705065) (lf 8120705065)) (node (lf 8120967257) (lf 765688905285763084) (lf 8120967257) (lf 8120967257)) (node (lf 3342663) (lf 8560226107782356140102) (lf 3342663) (lf 3342663))) (node (node (lf 99517145063587) (lf 8855355982071061905448) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 8855401042256591503444) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 8191327227616722354196) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408255))) (node (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 6863008549512073887796) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 7231799291609604079624) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 909818389160312864) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 7527046286976412385308) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 7896044233139708969014) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 8781541966586139164680) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 8191210143922015158310) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 6715389554328785485864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124061) (lf 1116994970223149114) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 8191264172823892541452) (lf 14832738461) (lf 14832738461)) (lf 3424599)) (node (node (lf 88859811120685952419553286) (lf 8855446054063609479208) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6912794691) (lf 9150593984532266614870) (lf 6912794691) (lf 6912794691)) (node (lf 7047258153) (lf 6125057705276382412822) (lf 7047258153) (lf 7047258153)) (lf 85771235917852)))) (node (node (node (node (lf 1335435) (lf 1080956278874701864) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 6863008545114027376684) (lf 3288670245) (lf 3288670245)) (node (lf 7047094341) (lf 131948912361572) (lf 7047094341) (lf 7047094341)) (node (lf 15235375275) (lf 7674701301061115166742) (lf 15235375275) (lf 15235375275))) (node (node (lf 647215) (lf 116557293076564) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 7527136372163099492404) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 1044909887320227848) (lf 6510223437) (lf 6510223437)) (node (lf 958517) (lf 1071964470836232224) (lf 958517) (lf 958517))) (node (node (lf 118209782210711) (lf 9150395794262824747036) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 7896161326730020814902) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 7010429357724455305228) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162411) (lf 8191264189316566958122) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 8855247895680004816936) (lf 4362346525) (lf 4362346525)) (node (lf 105015911309471) (lf 136352327729216) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401054597152) (lf 882786895388737556) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 954862086109429812) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 7527136367765052981292) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893214411) (lf 127551201411104) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 8191291199919214952470) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 7453232278088559411208) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7010510435711887654948) (lf 16577650871) (lf 16577650871))) (node (node (lf 270345) (lf 837755299309240348) (lf 270345) (lf 270345)) (node (lf 4362526761) (lf 136351656640566) (lf 4362526761) (lf 4362526761)) (node (lf 6510288983) (lf 7674521151578461880332) (lf 6510288983) (lf 6510288983)) (node (lf 3178809) (lf 8560226103384309628990) (lf 3178809) (lf 3178809))) (node (node (lf 15235080355) (lf 7822284270745919422504) (lf 15235080355) (lf 15235080355)) (node (lf 1581232) (lf 963882477154910284) (lf 1581232) (lf 1581232)) (node (lf 13134604255219359170628) (lf 7453277320681902964756) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3506553))) (node (node (node (lf 92918464454789) (lf 12214951990) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131685) (lf 963864885103083564) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 6124985639985762959368) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074449) (lf 7453250302382673575962) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 6715371533333206204444) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 136351522422836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510599237843) (lf 7305793433487435923464) (lf 121510599237843) (lf 121510599237843)) (node (lf 210014103650366) (lf 7969885242734605287460) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 864793389747929146) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 909804095509102604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490121) (lf 8560289158177139441734) (lf 3490121) (lf 3490121))) (node (node (lf 99517145063557) (lf 954855486690852904) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704884293) (lf 1008922871609426004) (lf 5704884293) (lf 5704884293)) (node (lf 7047274597) (lf 7010456384819777716246) (lf 7047274597) (lf 7047274597)) (lf 774704900767711239))) (node (node (node (lf 42334217805837) (lf 954868679756480523) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 7896026217641687826484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 7969669054559328321544) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 909823886718533664) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 8264916049926136627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 9150422830154240180278) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 8560199052099731406856) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293467) (lf 7453376409769309945894) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 7822194198753371848744) (lf 2214846487) (lf 2214846487)) (node (lf 4094074925) (lf 918839883811356736) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 675621310113693716) (lf 6510338127) (lf 6510338127)) (lf 3342687)) (node (node (lf 100617059377319) (lf 1116985074618499112) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 1117010363385954390) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 7231871356900223533078) (lf 8121032745) (lf 8121032745)) (lf 1116978478555529244))))))
set_option maxRecDepth 524288 in
private def p29864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc84e5021a0421c8270ed05504a1380e8488e031c3a04c47464e039c0639847758f131c2a01bc0c3836101c60a5c0d8831b04a61c8439387c30efa1d0c37f9065028e067c73f4e039fd6380c8498e0d026239ea849c28d00e206c484d90931bc142760408001028d426e0d88071009a0a3418d909d063606c4038804d051a0d8484d8252a13b3544130824f2137426c3914e03851a3ba472d8e031aca01c40c3836101c6098412887270efa1bfc0a381631ced426e3d987132131424e1b082530e461ecc389804d051a424c84cc215200d415e00b8025080140c6038807504a609440d7825d20623b02203c057080d1bf612990570df9424684890992126426c65f81331c051d263be8748a137425c84d8ccf0266385284dc3af0e8a38340998cca8e8b0a5c026818720ca1d148035097842a425a84cccd7026638723a2c7130f661d1284bc21b199d42561d783b11cfd424e18a83171c05424664481331bc11d8e3a587628e2f0e2450f46e380161b8c38b4f9d80723e72101c1b303c9019602a8065040540468088252a11f00ec7c741f9809a07e2846c0cf08ea0282845c0391f1d1bd637a80a0a1130d1c5b2508782be052a842c15f028d01960098064a10702ec059840080c7029c0598062a103036c24380bea0ff036c83ec489017d41ee490838b126941e611f8064a0ef08fc335860680d700ec11f806aa0eb097415c47358e6a0282839c291200d41c606d906e8ea31d443b0c7c30ec141be03c829b017d07e618a81f8a0db015414e80bea0d70c54803506981560b8237cc6f90141117605380ad08b91bbe37780a083d707ac0f950678712268a832c3610721117622e808ca0c70ecc15e47358e6a07da3a3c79f0e8d418613a866b05b9417e02981970a22048a3abc74b0ead417637880a0a0b7029c16c4ffd80aa3ff282cc29f07490936038824ca0af1e7c39250558102414e393877d0dd9414603a80d304ea40c2371c77d0dc5413e14e8200a09b0e141dd4061814e02cc0304ffd853a3ff23dcc7bb0f711bde37b80a09f7b1de43c387dc8ed71f243b5471f8e3e3ef415c504b8d6615f436e504983220ea27f5c03501a23e9a3e9c7d50fa63faa823c03900cd411624580bea087125c2c75041806e019a7ffc0a7015a3ffa808c0a120221c827e3c0391f8d40fe0d885cf03f140f63d98712a07702ec1d442bb8e42408415d5039a0060aea81bc6dd1f131b447c487d2a06b3dec3c450339f6217023e5c7cb0da140c601f808aa053014c01a9028a05f1f0c39047358e6a1c4a816c04d204d40ae1f08fb2a053034403146f38de602823a9c7b30ea5409e0d881f2a04b014c031500d80a24032811c3c709fa0fea7cdc0391f351bae04082b90dd640863e1872e80c300dc030501f80f6121405f501d8366406e02a82028e6b1ecc37946e58dca1cd280cc79f0df9405e1da82b88e1f1f04387501580a20182809c7c30df51d3e3e0874ea0231f0c378415980ee0562807c0e50241403601a8062a0171b9438b500985520cc20f5c71701421b9437b41e383c6004c0f5415d80ee0572803c1b103e10576076815ca00b0ae4801c0a10e5a1f04377500184760efa7ffc03d01153ff60d9820080cf01440334ffb80aa0aa40d982029ff31f6c3d5c6570dd31ba43d54ff78d521b6c7becf7d0d893e4e01d8f92874701dc0ae43a1874602e41d04ff58ae613ba365c6a30aba1b2a0dfc1bd037e1a5a7f9c6a30da93fc616983be9fdf06842cd4fed8d56179c3624feb8d521b727f4c6c50d321b9c3db47378f921cda3e3c6a50f8d1f163e286d09fcf3f842cc4fd78d6e0fe427f47c785da0c322cec6d10b3a3f5c3e34fe58d7a3f527f1c59b1fc31e04373c6e70f8e1b427eccfd90b353f7e7d780289fbb166c34e84c10f061db426b4fdb807e07927ecc76b1faf1f243c04fd58d421b2a381c7030edb1eec3b64fd38ed21dce3ea87728e731eec39c4fd185ae0b1405f46b98d7214fc08d85009f9f1a1c7c54fcd854a096a25ec6d90caa1f4c3ea87a4896b12d405584bc9f971a7429a84c109a93f26008802507d906de0db81b506d9146628f851901e93f1e028823d00cd3f1618480e9021d14b61e8852c86171a941854fc39f86340c2098cf09f873eec683841719dd3f06087802303cd3efe15d870f1f7b1f043964fbb8852104467a4fb980ae10027dbc2ef06153ed605880b700513ece34d85c71f631b443c687bb0f953ebe0db81b90d2d0ffe02b848d07fd3eb633686750542125c05f4fab8ade11a27d4c68b0d2214a27d3c05100c53e9607281109f4715bc2364fa18c6a1b52367c6a10d9d3e7e24484ba9f3b014406b823900c93e6e028823d00c93e6615086488a5b01ec24684448a4f14b434685269f2f122425d80a70b1d115e03d83cb08ad3e56243858d80ae0f24200458b8b1a02ec2c54f9380a203640324f9180a2121c2004f8f80a20364031445788ae12142224f8d890e0ffa7c5c5770da93e263ea87c49f0f06ec12d4f858f6e1e2e3e4878a9f0709a436887290f5a1f327c0c6351eff15bc36a4f7d8f6a3dee3ea87d29ef33de41b8837d12813de64a8837716c53dde1be838314953dd64a8837b12093dce26284c700513dc615a86589edf06ec15182089edb14ec24f8f689ed70ad413446c58d321b125e2c4a1094a2f127b4c3f90861) (ReplayFast.packedGroup 6 0x2841288001062604bc78b8e7b0656001c09f8cca800f359c73d83b31cbe058c3a18ecb018a061c037828b213206a409b8163042a0a2c003818703ee1c44809814886671e142cc413782863c747e38f210b9617347918f19092a04da0d4c21507660a2c02681f10e2a402c3878fa70e121bdc39680d903520ccc3e1474385160834062803304ce1baa389c0391f4d04be128828b0142000418981b1025e35441308713049d04be0d8828b025e1c4e391903d042a07c20a0d03d0e5104be129824f06c209846b740a184a23fac0978f2701423982097cfeb025e117209bc515080904be1288feb000204bc66b813f1d1904be0d8828b062604bc10b8c9719120ecc1b08c2d04a640bc3a1412f836201c4145804d06261ca43888715201640bc3848253049e0d8412e825f1912395c72c80c9026e0ecc09781811b2a378437b80e50e26057c0d481410afe399482f8e668e2703947ff8713093b048c35f832c8667127478d432b86561a3c199425180020c4c72d8ef31dd23bac1b082930faa359413082510e4a1d1c1d78c2c8fab3fac3e8ccbf027e39da3e7c7250e8e0e42005c28900151bae03686ea83d701340f54735809a1cd23e4c0371f4d051e14981468f870a3483147c1809e40fa3ddc47b20451ece2ec8fc28f5b010c7e047a380ae41e23d0c05721011e7e2158fba8b871a6c2e145c58d3617120f8c04d03e1093e038824e829301bc0a4414d80de0532040c06d01010fee02783fa829701bc0a541f5809a07d20f9c04d03e507de02681f6887301cc21c43078d3e0c1a26cc69d09b1137634e84dc89b71a7426d44d78d3a135a129c07104a510ee039843a89ab1a7426a425180e209423cccf771ee91e361bd8f6a8b8f1a6c2e345bf8d3616fa2e0c69b0b811e1e3dd87988eef1eec3bb475b8f761d6a38dc7bb0e351d963dd878c8e9b1f243b2470d8f661c32377c7c10ddd1cf63a6873c8e571d34395471d8e9a1c72383c74d0e0d1e163c387848ef31e1c3bc47718f0e1dc23afc7870ebd1c163c387048f371eb43cd47678f5a1d9a3aec7ad0eb91e3e3d6878e8f2b1f543ca474b8e961e8a3bfc74b0efd1df63be87a08ef71e7c3bd47418f3e1d02384c79f0e111c2e3e1870a8da31f4436847cd8f9e1b423d8c7cd0da11a0e3d88682985b0d840c3829307211ca602690728e4f034401a90148e43015482746cb8d761b2a38fc0791f991c4e0218fc48dff015c7c6444580f61112049c0750125023e03a808e861f1a94187420180aa0802104c0550411081602a8204840f0154103425b80f2096a37dc0791f0d13c635184f08243014c090412780a6049a094c053025101a60288068811b01d4046408b80ea022a048c0750121049602981248247014c09144f38d4613ca277c6a309dd13d635184f4861b1a9418643118d4a0c42364c6a10d911b3635086cc82af01dc0ab415580ee05520adc07702b5100e02b8402880b015c20246f18d4a3eda1ffc3d107fd18ee06c8f9a805b01547b740019c0600047798f271cc63c5c145806f03623a34065802d1ade098410a83b5001500b67469029027e335a005c71f049d0006812800b0c760a340008e5b1912354472f8e57042e01b413081b1049e40848484001805a1174037828d06c206c41298001042e41aa000c28d192e000462a402d80de0a347748cbf1cee35941b080c902c600b41308e1c8dc3014c807400ba04a002c31dce611dd60286789806f06c20a5c0d880a080174094005845d999604fc73d44018b6e00a21fbc62d0da903863d68728801740940058e028143094c39187b3200d002e37d800b191200be09f8e56801706c40268071051a014c0c3836104a61c8439387c30efa1bc439786ff001618ec0728121024a065c01780c9042e028407083b31d5a423423f8ea91d4214547ca8eab084a3a62070c187051a0ae412e90871ffd00be0cb80a701ca00f40c3828d00ea30b464b8cfd019642340508cf908fe33b40a585150a36057c088808d08ba3fd2005c28d00e206c41b082530e421f0c37887230f661c4c3708187009a03840a38161192e032410b802f0142409c005846f07820fdc2008ea08c770a3403881b106c2094c39087c30e5e1bc439187b30e26061c026805318ca368c064821707660284813906308de192c31d8dd50c9202a405c905502411bee038828d00a632fc72d8e770192061c1b081371b6603940908125014e065c7838eff0f861bec39082532062001c8424eff80921bc4050847f1dfe14540a08f04a00f1c4c0268315212e401a82ac0df00220d84038828d00ea094c0a3872102be1f0c045872f20e940968128e611dd63c4c14b806f03620d8412987210f861d0c0c38315212a4192812ce03051a41548498e5f00de39ec06583b32052359c0b1909900a640940538139024203946dc5099805600e4765820d04ce1baa849c28d00e206c481490931aa2395c130824f0e421f0c397821521210006062826102c60002376c6ed02c6058469246ed9abe05946d1400180e20d8412987270efa1bb40a38001010142461469090a12706c4038804d051a0d8412987230f661c4c18a9098a0d71c8c3d98713009a0a34835509181960ecc15c46fd862a1d120a3c071030e0d8437e8146a0ab0a347748e5b00e2061c1b08e77019640a46b2826102c60944393877d0dda)) (q (ReplayFast.packedGroup 6 0xa7c1d44f139e260efa78dc4971f313c667bd86d89e2f128c25e4f138e4616ba49cc93906fa2d5a784c5331fb9381618b8e049e0f16cc2e04f05898214cc26b4eff8b6618e42e085d31de71e543c44ecb89823b2a775c4c10a6615f47ec84d69dd3166c768c7850fb93b2e299904b09ae1db43ec4ec18ada1b5208bc56d09dd044e08b801102253ab607381569d570a941d34ea98c561b52750c3d11f713a6634e8e7b09b90fd631a83eb87d600541fa4e8d8f621ba432c4e7f81aa023a73dc7710f9939de35d8fd49cdf0bbc1b64e5f8ed61e2c2df867d09a9395e04481789b730bbc1864daf8d7e14ba6d1c6bf065d365626184f29abf130c2784d5185da0c3a680c6a50da933f612a836c99f71db426b4ced854a0e92383c7070da1335e0ed8e58995b185c36a4c978936167a644c6850da931ee085830e98cb0b3c1df47d184aa188a3e7c25506cd1dee17783668ddb042c18846eb858e0ee2229c4a308a5163608584f088bb18bc36a42bb854a0d94824425180e611f4377424f851a0ecc1c841478ae205e2063c0350119030e0c780ed02a9026631a846a80d7035c035402f83c60794178830c800f097c0d781d080030004003802f08b9016e16e80bd097100ce02286ea805f035c73d81391b71001e017805b005e03040038c891cae030c8068d50800f00bc04c809501821f440008033000e031c64b87cf0186069414f813118aa32b463d807500a603940ca87230242048c67e831309ee1ca40a38714818f0944017400785221bb47ce80c100d23e9c10580351b46357c0618006806700bc00080331cc6325c0668cf88067031c060900d0dd900be019802f00661f4415d87d1006604fc1278e8c880316e420042bb8522086c09f858c849f086c15d40e38ae63fca019c7d1052206c40268071000200cc6448c9702fa1bb407180db0f9e050c098829f19f631ec072819520be04840918cfd06261454676847f20ba1bdc817900b049e1ca43e0825d0416340433182dc8e4b15d436a40e382fa0a44026807119f2038c66b8143026233ec63d80e5032a417c0918cfd09ee11d42cb86f5028f1dec2c240e382fa06c40268e6508ea11cc67e8ced01c631ec07281970a3e048a071c1b105220d8412987250e8e038c18d8147033e30b2376cc9702723192019c00101ae1f443e4803285770a4415d40338066395c09c8d9480673e7406b8291201a1bb46af80331b5e04e47374d5f9a4a04e46af4db3853e0b7a3e7c2910362335c72f8361030e0c541aa87ce8fa336cc3e84e6787aa0f4c34b4db38002035c3e48db29ccb01c414983612021398e06b87c89b6736cc09c8e769cc3121c7dc4d73822a15d40ba4251806e094267fc4c309dd001e6af80071cdd031e06380c3019a35ca063cd5f018e3aa2656c20b041e0874656906119fd368e6d180c31a490aee0d882ba9cbf06c466b82bb86c20c5415d82529cb712547dc4e5985da0c2a6dcc7c91b7138760298195017d38560cb81209c1b18b43134e03841640526f6c3150e511f3e3e782529bab19a436a4dbf84ee1b526bbc66b097535ae2b986d4999f0e5c05f4723853e066483f40318222045c074830a8017035c7d340078062001a001c645017d000600080031cc2002c667813f1cfd002e775800b0e46030473f81390f9236fa391ceeb1e2606c403782911fd635ac73f817d0272050c09881631b7e3cb470a803301ca417c0ca8ed102463cbc7e385151e623cac2e6847f03d5002e105820f208e3b42003c263000d000e000800300161c8c22e4d71825e0fc2391c2151cbe01bc145804d1cf6032c0be8139028604c46dc8f1d1c1a03940ca81230242417c28a83131e3e3c6423f86f70e6a402c2e681f11e4206b47e38eca863f00447d3427b892e1c320d4c327063e1a5a064c62b0c4d002e001828b00e206c40648261018a093c391903d042a002c1a087288193000c0d48d51042a032409f8feb191106a6038800305160134000827b019605f46ea8215028604c409c8d751a7a34940ca80e50242048c82f83130a2a35dc39481a91ae1375613d800300023fac09f8dd49bc3124c2034dd582fa032c038828b009a08540a18131027233ec63d8c65032a0394090812320be0c4c28a8cfd0e5206a467647418e821c52019c263006535be2b984f08007396c0018ee89acf147c2034d65890e12da665c6650da932fe1e483ec8193032472b47d59f5e07923a1c6a10da91c3e14585cb0c9e3efc0f9470d855a1922384c10103ae00a213dc003042a03260018289000209ec064858c8dd713ac1f8458d80e204ec6d1804d028a04cc7558ded032a0394090812320be0c4c28a8ead0e523a840c481a9a01606a21e6c4950b1909ee00181b1051201c41e68d5f04c2031413d43cd9fd6325a15dc1410e4509ee127800b0e4640f41a081f084a303047d341f7832a1b820e8c2890576093a0d4c47f0ded04de01180ef061a07a2001c003026e089c10f8f091f8e3b02001ce77000604fc65f414b87920fc2001ce7701963fac6b28163076a098414480710dd6000c00540818c5e0a02019c033035e0204829824e829301c412f81af001504de1128cbe825f0f3c1e68696814309ec36a4007835e0c1412781d10e1a1c8a000c251014200047938e611e2635ac1498361030e06c41298725203239fc0b1814a8003) (ReplayFast.packedGroup 6 0x1540298051198604cc70350979c7e04cc6824f65816e02d4052805700aa12ec3248f0b1eaa173c7b2508580aa014c8424f0380ae01540298e3706323c0a199c6dd06661f7284ac6bd0d91424e00680190c6a07a2848c11106214236846833b068a200a846c805069e20da73ac5770221204602a805305da0cc2403c01b001a0fc402b80551022202c4098817100e0f8c0d38e9f1cea173c74b508790ae0f8c4314def80a601446f78c7d026232626f7c13f026637ba842cf0b063238fa830c0b7014a4182840c23f00d1093e0c0824ea0f306b483ac29903e541ce2ba84eea0d700ec03350659f6a3ee2831c1bf040140fe1d7822705793afe26483d987b21a5a72ec0e900260bc40874e1186aa0d2c4d04de38d4a3e8241fc175028e039c1d147ed8fda03e407e89568fdb246407d8ac28fcb20fc3f280fd0fd920fe07d80f9107d36360298123003a02fa69fc0552036007c05f470380fe0e0c3814d318d561b12621c4c318731afc34b48d18ae216aa45ac3e10be616fa453c6a90d89225e2a385ef111f0f8c72f488d8cfa13442e248738da621ae0ba8173007a023a3b3c7b10ece115242fc2f3020a0c3a3fbc13f028a167a381c1690e06136a3f8c0010fee1fc2418c3b9105f0abc32b47f7a04e20b43f9c6070d911fc600090270fe21fcc000807b00ea01e43fb835b0c5e189c40a8281050618942d882af038a18dc32b85c1103f1d943d447f790e60d1441147f38002409c3f9881f0bd623423f9c5fd0bca20623f8c8d910d60d1c40f47ef80ea01e416381db04f91f8e18b8ebe8ccb1da43b98500800321e442f86650fc620c44208e7b000241743f880a300420074007882d0fee3f542b087ef02223e9c1f8811b07c6360409d8c768003384482e884100f601e403b8001105a3f542b08e7b00ea008400783f10fe615bc2d288a7111e046c69c47f39aae1fca416c0b1015e01ec03c868b20611fce73d8075003a003c08888a7112e223c03f80fb023634423f5c0fb1af91f8e81f88be8ccb40fc45f88b50fe639ec42f8e111a7e1f8c3f58021001e1aec364866507da02c405184b7111a0dd44178c39105922363f98e7b10be384469f8d8d0fc61fac010800f1cee1aec364866507da02c405184b70a6222344478c39893e0f7c77e83191c592236446849f0b321e043738c390632310a422c1c90b8d1fce69f88a68fd701d403b85750d9605dc085833b10891f8e69f87e30d96229a3f1cd8d1a7e02c40518d310fc61fcc3f883750d7639dc36485310fd612ec3fec66b077d1fae3f7869d1fce01ec03a8021001e129424f87fd0fd618c41f884669a63384442f8e7b015e02b400e800f02220ea46984d8d9cba1b4c69f8de30d9202bc056807b00f2189483186611b19418e05880af0c91397669f86a11cba1b5277bc4a10ca939762bd8de30d92397473d80b1015e008403c86491f723e1c348852f114d397605780ad0cce36326f1c6bb114d34fe72e8de29a733bdc69f84491a713bde225844d1c59378e6f1885e8ccb15dc3324de389ee384473d80b1015e02b41d485911bc53846057801f0411378e03c80771bc6388c1b0811b1c21388e71183191ded39762be88b498df377409f8c6e9bc7378c18c8e5ca0c3197c25d46658162028c03d80750042003c1f8846508d6199425d505f85ba0efa82ec55f1ced35662b78d58a0ab3dec36d4d5780f601d4010800f0c5a355a829c3e50b7d413e3b884d48d071dc434150498aee11a281fc34910bd40c631386290c561922814c6370db536361d483b89ab318c46c64d5787e211aa698cd571ab20d84698473b8f1e1cea813c07500f20b3c810484180ea01dc42050258ada156c6af4d9b9b2e058c68b4d3180ea01dc6988d589b1b01ec03a84ad08d1355e03c8d8d1aae058c0b28d9a9aaf363403a80791a3605846ab48418ae205d23f3c7e701f603e442047e78fce03f43f74d7d898214e426b4d7380ea007400780771ae605c2698d025063635f46ee81671a61409603a80771c9a362c0b38d46a0471ec43748654a04318cc14047ab8f561ec2808c7b10f1e16fa727c1c91e0d363603a807900ee352472781671b19214e1c6838910a53fd67c486da9ab301d403b8d4b9ab2352a6cec5f31fd135667fa8d9d02ca35626a5cd4b1ca1403e7ce83bea01b12ec23450078da605d273dc01d015a048267dccfb0f95363e73d84d49a97363c0b38d4a9feb05840b18d1e9fe70a8c0dd901a9fbb08b41014fd9853a06cc116901a93bf010404749cf93be0f844e741c18382070c34b4fcd8f02166a7e2c1b30462406a3a8c479078e0fec3a8843a9f8711f41e385cf07f53f0614b818d0de53efe35886da9f7712542024fb78c561882777c29b04da06d412d4cd19f6e334410d8eee9f6f089c10a822519891f4e3e987b48a3b132428e83d50d2d16362b8855b098616327bacf75017e01dc1b64f9b87be0f8c4484f95889611246904f8d8dd21ef27c3c6290c5a1112717c42b084238ba7bbc04302293dd603c82a5017d3dbe2968f6b8c5a188a079c0f307453cc602380289e5f0b3431a80850501093614482b920420932032c0bd01560192796c01320293cae32882bc8253063c07681289e4f1434791c49308093a862468ea09e4309e4171c0d3011d0b6e17180a905b53c7e1c982f506cd395e2bb8e569e3b))) (q (q (ReplayFast.packedGroup 6 0x449634084d6a2470e041bc8952a24317b432b511f923e0df4557511d8aa243ea383c70702d1446e2d985db202144662528fe0a22f1e9c32a51158d6218e436c50ff838a43fa889c2c7077d44461c0837912a1443e36486cf0d76158a886c02905fa1ece26586968f3f1ecc3cf510b81ca0cc2884c4910ce1441e1f18fcaa20b1dc43df88a6a20724741be8aaca20318e47df50ff855e0a1249ec373070224f287ec5cd1ef943ee37390f98f6e229a87bc91d06ee2a6a87ac7b70d8943be8778a8d06ee2432634c4a51d19316662c8c68a1e717bc4b950f186e60e041bc8934a1df0df41b8890a907f15c441f470983be1c22732c1871cc904de07281369dff176c77f4e558d62395281fc28d207d3cae0678f2a9f8301347e050178196405a387c2190e1d42de06c87c899f3126c67c4d5d8c5e42da62ec41b18b9353e6a78d5c831306240a64e1186b23842621c6a318851f0e06587c28f830a543e047bb809e1eea85fc193217d43b60c98156989315dc6244d578ade355a875c5db1e0d43a615582088f47035c3d14f0b8aba3c2a37dc2a30df522e62e588b8a1cf125c15380be877b0abc1de50e585ea0cb2871c0fd1af9438615783bea1bf0f842df4e4f8bc2393a86ec0230022079a86dc1b304093e1e7c38622a1b31a5419850d785de0da27fec22d1ff9251e0d6820f03e124e649c837106ee251a86ac37106ee2522869c38107062872634cd7f18fe04b463450d18ada13c262ccd7f026a04f462c50cf8bde17942fc8c2099f3105481647b398be1eca3cfcc5f1a0e1e7c6854c5f99f2317a866cbeb07ca2f32865c5c72193207c32b50c7835a0a5c0f840c781a2031a862c1b503c93df63548f7d0db1430e1b683a8a1830a5c18a8734a17f123c2c750bd8c5a16dc2208620a17742ec85e88ef0396240285ec1c70392246285dc8db11d6073446e42d985b218cc17050b98366082285bc25504fd42d634586870d2208d40df829d203542ce29c853f216315145f150af80763e9a840c0d7210141d62e79074a15b15dc0bc4f0380a63c0c20784151c59429e2b984f4a1471024682509b8f02167a7f0cfe10b3d42162d286d4a05b40b421084271ead40b67a0842d1e8d3f5e2b585691f3715cc26184f49933324c64c840919293c0e029805118ee3a6e2048c7c98bb104c62e4e978ed6136272ac6390ba137fe348868b0a5d370e34a868f0a5d35de20b842319bd35766ae8f43085e3d1a6aec425084e3d6a6a7c40f083610647a84cf98832105420d8f6283d706c40f54c87852240b262bccf5081633a244dccf9089a315a445cf9b11160f8444d4c639d2e105474d4c5f98be10ac2168f5a98bf3d4c2178f5698bb10346714c5b8d221a2c2954c4b8d4a3e2a33dc67b1caa05946ae467b82ce05846a744ff8d0219ec27f4c498c6a022423648c391823174623816318b523064608c4b02ca321a460c16702c23122454c1cd0b8d2186842886091430d54402480d8b6616fa405c4c11fad201e403805700a6014400b800d10163d9440681152142226409d88a1081204b463c48a180a601440968c769133015c44c84150842370a44cc05700a22156631840918c1205e0298051213520367818807016e02cc2ae85911c6e014c028841508123204673812d09d631aa405cf03100e015c029880b101a1054210813b0266360c2758e28901b3c0c405880700ae01540298051101a32f4639812d18be13ac851480d9e06202c2ae8817100e226424f84a5101a228443488550c0218c42b98d012119228608d88a0901b22bc300880c91433c0c2ae80b70166014c02885911901226602b805300a22184454811b18f20fe4461480b902e014c028801b001a37fc85383f11016218444c90ad1181202e00d800d100e0fc46bb805300a212944508601100a202c85688129143014c02888a110d22324856c3e3063231da842c4a510d135de105801b001a0fc46bb908500a601441f190ab98ee42a60988c929aef35dc40550a7900e108400d800d07e204cc02b8053214b10547144dff900e015402990a5084204cc8508dfea14b01540288057197a4284851c4091975428600d800d07e1205e40380510d92205c71b84150826343a71bc05700a6014467981331c6d418635d86c89e073c0c403805700a2418468484151eb1427e26084d49e07201c8308fd500a6015c29386bd1e0610ac27d4f0390b610447814f658d7a2042776ceed0d763d92785c6bb1e15421643181ef118d3bb67b28f0b1dd93d962a1855511513c2e02b8053098614aa776c54f0aaa22626bbc89f03de215a406c80d10b607bc4564817816e02cc35d859089f7015c02980511a12320427d8cf2900f201c02b805500a601448308527102e34246408cc319e60c6427d8fe510b5205e4038fd5100e418402980570a4e02dc05286bd0d9e35dc40b860109763d948428864902f2034402881707f23c0a6bbc0b7014a015410d82251e1635dc7765061816e02cc73b859098e304d46384807a0c2201a84dcd7f213604e484ec13118b1426e0298d7f00a24266638812d18b935fe09f813b026635fa830c0b70166163a403c8070d4202dc0529061096e35ac84bc0b7014a12ec31884b6a0c3014c0289096900f158c35d86c9213202dc0528def20c212ec3358601077e201c10d805300a232040988c9ca133) (ReplayFast.packedGroup 6 0x3a0e1d783b11d05279e2be89e6a5431b0434b5279a4f238441a789cca53f4a7c1a0835513694a7e588834513994a765ab838d16054a6e1c5838915fd4a6608f8daea52f4a54668ccd10452089c10e8cb6a52b479c4c58341131d4a3e35e928ea52715c43a1529181d203ac34b528f85f20cb2946c57701314a2e07381749ccb06c4732528987124402667c49f199d4a1e02980b3074a0caa667c3df0a8e3d221cac395199d4a169428b8ca507154494152818a9e4a02600cbed0a723002942c539172915062a6854114a14a0e2a08b82a503150c5ec527f8ae216ba531ca5b0a72298a852ce2d214a31da292c52b1c2a149293ec5710da9116e22d85aea4f71acc3588bfea4f3384455752778152029c1d3527588c2051a939c5710b5149c63478fd4a4df0f24201526d848e1c4c121526b8bbe30921dec385077936763548d9ca4d3494c185526789923afc1ed526580ba32c2865c3e32195498e1f08ab09f7b1acc7de86d8a1c3438432b52618af62342132c2650cb1497e05585929f133e2488044af8f1e43aa253c4af094e02fa7edc57509e106d60da8fdaa4bb0d2492dc353150920ee1ac883aa4b30f9c27a5257808e0fbc92ac02703c93ef67de8500a35b0d648d651c3a3862b7a5cfcb9f06f629a2929c1d703be00a2928c6d10e7a03f418351458c6211b289dd145069a44ea8a2d14515490cde19b8adea073033c328828f2071493e3188f8aa49b1ddc280524b86b22c0a82ad0550f49492634184daa38f157436651b9a38e46e2923c34b158149163b290eaa4872c8c1a08b84a4830cec594523f8bee017491388449dd31d7c3c846dd9dd21b728e5c577239548f6554837b142d48c611886c8973348c45cc523b86962b0a91cd115175148de1a58ac6a46b0d2c56e5233834e1e048a6523186962b62865c5ef21952fce2be8bf2a45f082412051e78696479a916c37906fe291a135c37f039a22a4135872b0f2548ae19d8b4aa31712948c55117894a17bc44b911694cb2e641bd8a64a4531d6421b52278f221d7c21b52259cce101a911d12f0b8d48861aa8b98a43f00f408a521d8982199290dc0ab0b21486605d84b6a42f0d5c4d352158f52195a7c6cf8d0cb104ae095859aa2f31e043eb9178a427132434b5211876240da907c7a50ca91eae15a87aaa41b03dc3e351798d6615f48bc47af8f0a1eba905c3df1b1d3aae1b68eab06d148263ca87a4a40f18e432b5205856a0acc4e2520385360d9a900d1db1f1a44aa8ffc7bd0f36174a2fcc5f91fd146fe8df8aaf06f628725a3c547168d47f62a98b84a3f747e45738547159147e62a9854d158147de2a68b22a01b01d403d80a301624032859c2fd06cd42c685885470aae42cc5ec50b1a16215348fb50b1a1622f428fbc53517ed47d6091832aa3e728441bd8aa295070d2454151f18bf2179457851ef85de042c18651ed8afa2b2a8f5c98f06f625d28f4c5570a8a2b321b5c07700f20daa17ec2fb05fa00a20bbc07700ea05da8f3c33b069e26928f2c34b06a60cec58851e3894a3dc28f0c33b06962c228efc3db0051471e1bc91c6a3bb0cec437518b8aaa462a872c39321c9476e31c85e30ca9476624a8406a3af07341bf8fb2a3ab154c2fc90faa3a7068459f4e6d856a067c7364fef8afa3fba8e8c3f91ca9473e1c983baa39b06847f14f198f8a1ac431c857d1e3144d626191349eab0a3c8024f4b824214ba682cf4b1eaa103c68251cb8c621d0a8e4c37f1491471e1bf8a44a38b07340e58980a26b157489a51c386962e7a8e0c7390cff19fc18351bf86f20dfc52651bd807a034c0454337866e2e7a89bc353226d46ee555837b143146e650a837b154d46de0b584f4a36b0e041bf8900a367127c2cc51b19f0a1b128d7c6a31ad718c46b544178852108c20b8f40a35b0d2453c51ab85ea0e741b351a98c020b4c12151a78d420bd435e8696a34b0f848b3504fa09e1e428d1c4c117e946860e681cb12f545c68b888ef06f624328cfc37907020dfc47a51798db245e42cc519d87ca397a8cdc1390b3505a603f8168a23b1a7488e51998d761a5a8cbc681060d45968b28790a32b15f436c51938d7a0cb28c8caed0bbe2bc28c7c393231b0b4c1dc518b834e3f828c4c6bb0d99363e34e8d8ea30f1a748c387cca24b449418351878ee2438a8c2cfd1077d460e35e9172a30303ec26e517f895a19b28bec2d5058602fa8bdc5d90cdd45e624d86370cd945de01f8092a2eb1a3c36443d987ae0f628b9c6010d9145c61c1837d141545be1bc837f148145b617a839306d145ae07b9164a2d31e443c9873d0ee20c1c34084daa2cf16fc7c288a6a2cb1dc426e51639cbe43e28b0c249018e0a12884c4852211457e19e8924a2bb0e141dc515b898233ea84fc3e5213d2cfe2be8fe28347068c5ee4337866e2cfa590c38b164145661b3819102ad17fe2ff85e713f5455e33882cb0c1145561a58baca2a706844a6515181760e9a5f7c57d17dd453e34c869b15d94536252859ea2970dcc5b15149952a0dc45535147802a079a8a2c33d160d450e19d8b3ea2830b1c142513f899200a289ec4dd09aa0c14446513b86862a0289cc025002a045289bc359155144d635d8524a267083c2e951318ade12b42d5512f8ee21e42896c91b06fa2aaa895c5e31a6144a631c85e31fed449e0c780ed02ad)) (q (ReplayFast.packedGroup 6 0x35366a6816502c2356a6a6cd4d02ce394a513ca271a4517d62fa8d189b1736440b18d9e944f36840b18d928beb362c0b18d988bd34cf42f485f513fa178c4fd45fb8bf62a140e38a268bf7072c0e48a068beb17742f68a008bd317a42fa85fb183d4cf699e89ff0bde281299ec5fd0bee308a99dc8cd106a07344265339826204fc0a18c7ea66f1a8c760533580420fba999c1c104b54cc61e783eea65f070438f4ddf8302377a996c0db09714cae05380bb09714ca620a8d82a13b00449945003832e049a795c1391afe42726a4c07100de3522126c28f20063caa0d7c1af04be09320a4cd1d1a2e052468d5329804a0fba802c0710512097c8024df7862a37da778c3191de14c9e06c8068a64b18bc949496992d2069c4a7532383760a8c10052e381da4b8a990c03702290c7e0938125014e0c7a98fc2ed00860c3298ec0db0466405298dc57d2633069c0d08948a0d30a848348f98a62f3fac120463d8c6609fa2bfc63d0afe1b6298ac0e502494c4e1558206a2eb06540934e978eea0f7474b5105a2ea0c2a29bc4c10a6e441426b53118d363fa433b903294c7042c3e345418a82298a986c62d0e853fde31c8ff690630e143d38830a1c312841f0881f8caa207c2df496b862a4bfc3a0c74106b90166474894b00b23fc44b590e10c5a2552870c96921c20abc31c89670b66176c32b87a70f16437a870c3b9070a44043ed931112cd01664a5805911d20efc4b381c5055e08ec169896b21c225b44b4863921d6207c89050e1a12a25a44958eff062a4c2a7fbcf070f161e9c8704059929623a402c896d1fee245c72c834912553fde02c835312d9258631b8ff68f4b1914311479d87360eda2ebc38503da0cb221ac79b0fb501664b389690d6216cc3d2896b05a6180433a85d70d921b3c124849b0f3a1aec29880590ebe258498683f908691e964b485b30d62176c31c9313055e0b1c32b88ff0f4e1ea43d2878b0f0e3dec87585d32202073418a89171cb224aa989c96926221f6c8ae9100a62318e42ed85b30f1e1e6c8d4c6e90b7e395420486548baf25a41698601235219bc36481ed0c6e1aec2eb83f912c14c3e1638d5ca61b177c4b4530ba20240d48755307819e11d48025305808e3b327f0c1a106ee3f8283ec0d900a2066483e530380f20a8c05f41c384b6070c31050ed81da43b271bc76b0eb1229619d885a9093229440344fb914a13ea41dc4a51bdd13ee27d88070ad113ee45288071076229405b80b30b2222cc02984fb0a7e04cc721483b90860d4c458483786a620ea29ec53d06a64c1a29ec8b32606210c05b80b30b2215f471b88b32606210c2be80b701661644983853d00aa014c02888491986106c3e98385260a0cac41b4849909243f62e790fca60f4c0c45993071096210c2be88069de30c5c7785309881e3d32452c8b30afa2292983d303016e02cc2c888b3260e22c498483f911a54c262be8e36a60f22cc40386bd067615f442d530580aa014c703c317062a381a981c6bf0d764c0c8eed1dd10954c0e35f8353069220da980c6bf10214a362bd87d2905f1ba4417519f80aa014c891c6930d160cc2863c08d05091f4631787d08dc706b437190c6a23f448c88f4eff8d623bfa795c28f1e55157e35d855ea2e30224946514fa33e45c2233c69f229d119623386d308c94bfe18a90c6a07f0a3437b86e5207d4bf634d86e6857f0b3415f80bea5f703ec67d52f9808a3f24088455f8abe1b3297bc1db06150fb602283eca5eb0bcc18652f386ee1b9a3e9c7d3114d4bc61a9835b13254b2e03b807502e9479603a807b08d546b66a78ce52596342a794c11d0a564b3429447b3a56e1eca444c88906962132068c0d1011d3a0e7418f29076a3a4219bc33723ca46b293dc6930d160cba8fbc6a924f52d1e8fb8b469eef05e40ba80e71eed4aae022811498134aac60452cf814a02dc25b527989920f6a909c6bf2425384670892789fcf15f47f34e119c224b3a977c35b25db0d244d252eb8c8e4b9c33852e986e2282296dcfb91e2b163c2974ed580ee01e41b64ecd80f64b6a6b6c58f217e35a60cc83689ac7358c78a8d6d04c63b526b1cd6304be099c6b44d639ac60984766471787161c5a973c29b0542188a972c29b04b548660539218a5c7063c091505b8172416a970c34525bf0d3c54552dd831e03b4090517b8c6e45ea96dc3cb005128d61bf837314694b6605e825aa5af13d496ac69506194b4e198832d032a048a8fbc55323ed497e053925ea5a30aa480d52cf86a60d6c4c752cd89263ee20a7c14f02e530e61768c38893b127419552cb881a33c2964ce611cb619ca95cd1a317b54abe33a92b90cdd4a6e94d92aea5670f2495f5067a566419c4d252c7866203c434b52c58152029c1d247b38d7e1eca961c6270c8e096a960c10100514afe17882f300514ade17b92b6a50f015405a9286a57b145c95dc50b0d2d4aa62ac92a8a573122c25b52b785f200a295ac489096d13f664184fd19e94ace1c5838d136d4ac6155901aa55f2d941c68b10a55b127c2cf52ab8afa2fd2954c54f0aaa2f8a942c4b70ce14a0e9419284a54f151c29d8abca54b15d47b98029020613c28fed1fb069a47f2951cfbf18214126044904895ef0e241c58af6968f2d1c59551fda3fa2e342a38ba6a3fb15348fe4b6b87122daa7b4c4a11ed1) (ReplayFast.packedGroup 6 0x65e9cc8c471a2a11d468c8c311f02347414580cb032d3e0605d80a7017208fc33582dd09763e049954197a732311c31d8d171a2a11d468c81311a2206540c78197207e347c6898d2b207a01bc7e0888788fe221c691503f88ea34640ca8d1f062a251a443c48308f634bc69283d11cb5220e33184ba88eb3454991817b027e311c11b8233026234b468e8d11076a032c0ca818f032e347c1db8d131a5601bc9c88d2708ea165c329903f110e220c2d586d30ce93e467c88d22a7234c8c09f8c47046e423c69081431a5204c4688939d2722348a9cec5151b314e6e05d80a709754e4e0658d14852b0a3c14a5323a6464e269cc8c46a6a34e246885323814e01a2113c2271a394c760a18d149f2715b427a447d8902120c23e8d231a564d4469242958c9e0af2144d015188d088e45b82891a360a1c2ec87a11a46088c20d8c46844708cc991822306410a2614482951a3a34bc06d848b20d90c869c98d10844708cc7c98d2d06424c7401c8d171daa0c3c111899b212a0d4c4ff5399827e34529cbc237272b104c6965393826234529c8c40d1a590196032801520294e3e6978e5b271b00547d3538b883e34829c4c133188d4e1e7d38c46a15f05fc0c08d110646347a838c1990b2501960328fb89e63014406b80be8ddf0c8c149c1311a2101c603882930de506ee14582911a3a41c468d40cf825e3cc2039c04f08e201cc0668409082242bc6908d291a5601ac68e81bb0efa1bcc377903d019d1df60bd817f02fa3444689851101da048a13dc3231a31033e7938d231a2a3f1c68b872d019e41ac3be40cf8376082c11b80cf1a3234bc1da92ff057a347c325827aa15f01cc2098d2d081234840358d1d037634540668473009e060c37b86ef20164e1c05590ae83770a1c144828b1a3634640dd823720354e1e68a84091a42104c696806b1a3a00ec066872d00ce3f1c1058237019e345c68c8d2f076a4bfc14582bd1a3e192c3865385881242bc6904f2d9e5a1d5605580271f710f0e1af83a8841b08341e185cf0eaa402c83c5383a1023472067c0cf2703105462350ed881a34823bec4091a4107ae03881ea8e97086410682171a5a345c623874b0c76349a3a5c4131a5a10547e38c46800b032c0c180048c871d2c68d8643190d1d2e0cc83651a2a05fc0ae8d10800b193c2e5821905161df400281f30c871c643a586428efb0a2c02686f70efa190a856c17f02fa344468990ad21d9033e14786510416033c11b823d1a32345c2e79079207a1cc49bfc2bd076a34529bec6d71a3d4dee45b864d0c9e349c68e829f0f410f0e2e783c309020fea9bcc51f26cf1b5c69552a38c6221ca729ce5319ca10547a44e538812103c6814dfb86161f1c6dec043022136de1bc837316ad30de61b835306962e0261bca9f06b22aea614c6db0d524a8a613cc27185204cc61b4c27827e04c46134dad8c660b2c9b34a8da6e20dd41bd8a8c95f336b46db825f1b790e2e1c58b0b071a2d7a1c5c38b07122be26f8ce5307160e2457d45098a26142434b47178e2e28841c68a2e9a6f4de41034c7198e2326c0998df098e305146384d339a66098c12f8d369a6734cc1308dfaa6f342e412453778a461a5a9bad2b71b454dce9b988f901fa23ba9b9c0f901f6283a9b8c37906fe0dcc5174f958aee118a6f4c13f026637a26e9cf951b8d11369b88dd3089a349a9b8c44f08923492866d0cd18413b1e00a8fb89c471a143448330998b00ec80a4229998a3b1c1148ca2998b08841118cc49c0f381c711536f86da06441b3495992b203f448d50998d26186c8615031a062069c0d088e2a06327140cf88e89e57263c8d089c68b431b3c31585a120c2162a6bfcd7f1e5642622d0c5a10e853abe20a840919d120e672081311d5d20a620f8f5282ef042c0bb4825905220e41ba882482ef15d40bb4d9b80f601e406448bb8946167a45bcd9b116e177445d482986e60dfc414483d86b20d4c41e502d82460cba810c07500f202026d5c26304c236aa725c6351f151fbe65287ef0001366e9b885d926de23526cbc07500f240826c4c5d9083640b2366c6bd0d99354e6cd8d8882cb354c72581651b2d33de842867498a3173467b4a2782ca355233dc67b144d313e03a8079189b313c8188c4d04be3142818c26104c6329a76acd170b7a3482737c2f51da9332605880af00f601e48184ca580f201dc7374c4f989e32941338cc8a6e34dc42ef88cca6e317649b7c82d0d914db60988c94a6d718cc3a1536984aa357414180d301194d9e0ed827ea1c317bc87053658de236e40218258a6c73fcc85a8622a6c30e0c373509b912e426a7c2cf850b854d7e7c290ea985f04ec0348c2ea38b266457081c9142929ae8e28a6b038e27ca9aec2551e3d4d6e2d99010a6b3257407e891ea6af03f4578424d819e093212cc25504b207929aac57326194d4e16482848e4b1a8c39253518a1a0ffa831c2a920c54d3e351832d066206549638c4302454d3634d8fb0a697397c87a4edd995e106476e5349807a024a8b1c2f106151ece3d980289ad30f7c2f991628327064c6b440d18da60a0201ac03501a14d1e812856d0ab64d1602284eea68715d427a53418bb618e435884bc9a8f059c0b08d46a67f2ffc29c8beaa67b09741af825a9ca72d841c68b0c9b33121c2024d938c021b3a6adc69d0dcd)))) (q (q (q (ReplayFast.packedGroup 6 0x1240768d1301820aa468f82a31a360d849c980f100de026c24086f70dca037c1d79393035e0a5404f40df81da344c06080091a320aa468f82a31a360d840c48c4701de08941b782af075e037a0c4c0ed1a2603040048d190552347c1518d1b06c203bc1b780a90022380c68f8d1507664e4c15781af1a2e08bc06fc3b7136d002606080a9002200241058217051100269c980df1a56120c004414da116349a004c0f1009a03b4689806f01361bcc3a986f7201600ac07a8d230b9e41d439a800906260fec27b812681eb030405e905681bf009407a84770902349c06f8d2281eb01349c980f1018203b4689806f0136009437b900b01ea347c07880ed1a2601bc06080bd004a359c69185cf218103d605e82a51a3606c483a8d671a4503c6076827b1a25037e28f86fe8183067406090571a4503060788d2f0432007400b802b033a02fc06081f91a3e03d468c804d01da344c037809b01be173c2408d1502fa1bd439a901906260f0c0a640f18432007400b802b033a02fc0fc8d1f01ea346407680f101de009461882231a4a062412786970c36426468d8313023a1ca43888761051506260ce86490c9600ac07681f91a3e086400e8017017e0304689809b01be0c9c1d483a706be0eac7e88d1d057a1cbc80981891a56148483842238c3218741118696851710ec8ec83c71a4508660ce802504323ee46914219803a00ac0ce80f51a321d2c68e8f310431088e19390c28433086c623419d844603d407682191a5e05c468a8d19019a349c2438d230b9e06744b2422381da344c111827b82fa3452111c011044612342428d231a4e02ac13d422381da344c07a82231a3109ee20a938684473494237806f0136013437c876308de0094008843b08720f1422383ef1a4107e607a8d19009a03b4689806f0136061c0fc8219044611bc24a84910df2348c6928763078e10ea111c02503f2088c10c80ed1a2603d468c80ef01e2007400b802b017e093c026802b18620a2c34b861b04f50a2e2908592844707e410c80ed1a2601bc04d818701ea3464026802501de03c400e8017005602fc12786f90ec6088c80c80df186234ac1458d2503120d8468d861b0d2e10ec1e38d230a464762145cd13009a187413dce651a35093e618824f1a5611fc23d8d231a4a476430c9376849f00ac618824f1a4611cc693827b08f2349213dc6490966186434b85210b21093e28f91d8844707e410c80ed1a26061c07a8d19009a01bc04d80250dea088c695824f08e611c46918d250a3e0ffa127c02503f203b4689818700de026c07a8d19009a086437a801d002e00ac23780bf044634ac3998d2720fe036468a8d1d188e0ecc10b82bd0c961922111c47f1cb6348a10cc017003a00ac06080cd017e122c69341f9802e00740158d2f03f20304066827b017d07e669780ed1a26061c07a8d19009a01bc04d82190dee1bcc8058753044613dc9bc8d230b9e0fec00481f884474d9c07a8d19009a03b4689806f0136061c10c86f7201600946f08d230b9e0c5486089470e96086c68b8d1d1f3a311a10cc0ef01da00942418477090234ac6938d230a321bfa07ac2190646347c00b801d005603d406080cd017e349c245848926ce34ba07ac023203603d4691804f01da344c10c83231a3e061c07780f118620ca434b831300de026c1118d2f049e349c23986f70e920a2c1d88d14851730b430d8d1a849f03b4689821906260c8c68f80f51a46008c80d82231a5e005c00e802b0916345405f80d9027e311a111c20b009e061c037809b002e0074011802b09021bdc3a486e50446349c13d80bf01b6345468e90170762093c12e8c2d06be096c68d427b9a4e12249b34223a72e4e0207ac2190646347c08e802523b2101c697849326cd027e69682311a2d026e01182870136082404d82870046406c07a8d1d051a027a07ac02b01e90866011820881eb08d41198d2d188e088c2168d26813f347c3778d14813734641488d1b052e347c13d8365004a007400b801105fa086414c8d2f004630c430d809b1a5641c4265910d0a4203d204dcd190522346c14c8d2f0c3a349414b8d1f04f60d94689835f002e34540dd8d27013e026c06f80250b2e062438087630efe10ec2c283c709ee4764691427b9a320a2c68e802b003a0a1c10c82971a3e005c05f82911a36008c38f82cd19d9086668c82911a360a5c68f82991a5e0a1c0158c3104320ea417c8d150c364b1c193829284330a6469784911a4a125469183c7092e34ac1488d1b052e347c04f80df06be0d9468981890e021d8c21d41bb853234bc015848b0375012e025804d04f63442109c49500560a84798800f116e1e8c69641f58822348a0e9c2a1208905160a28c46832f00ac143828f1e6234720bdc2130432345c7ce8d1c80574e64623802b1a4602ec0538ec71f4d03360668d14805700ac69393810056349c0539384805711d468c81971a5a08740158f811a3a065c6969399188e11d468c80a71f3a345c97f81ad1a3e0654688831902f607d2015cd1500560a4a0bdd38d1f2100ae23a8d19032a347c14b818f1a264e646238f811a3a3e7468b81ad0e2a1d1c388870b032e34b468a817b014e02e48478fa7062a0ec437e8ed5002600ac1c88d1b267a074a7c8c5cd1f213e0623a9399188e065c7c09323055e090a7c0c0a70e25) (ReplayFast.packedGroup 6 0x27f210cd0cf043217cc2f38c1e8433433c10c8c22844f08a410d820f1969088e3428fa08433433c935408d811a17cc8d84217804e096c15390bc842718cc951420d804600440f242018be218e48648e4e83f318bc12a828283eb128c32a41f38c623dfa0f5cad9132e284c7278ada81db0e4c8b680ed065d000e323800283a70fa485341c1a63e39620dfc2ed0616368c0f0811d005106ee31a8284835f0bb472c87c707720cb40218fdc835b15b42d741ab804a0054087419d833a03ec07e891c833b256c07c8ac6832f03ec07e8914831325cc07c8af282f705ec6c2813b18f905ee096813318cd05be5f8857d180905365f98c06829305246f981331939052609f81311901051605c901a8283342468686d719b503d6729842119e103c635086bd212a3f948c9832f077242d495d92e281df08d41dc40df98661c1a066c6330c6a12e204ec5db0b66207a04dc62b2662188204bd33918e102561ba8a94811b17cc2e3407386f64bf2037c62f04aa189a032c1e1021a0c3a027c6352091012e349868b06590126185831101d200f40b7808d0ae6044201dc19102e100e6150866305bd00ae32484910c4d002625c80c11f4100160029388800f06fc80d400581ea00ec69680051a5e001c06c8d27092a3ee41e4938a800f4e3c002c03b1a5a00142e48d230b963464003800901521d5480d4009807634b400380050b92348c2e580651a3100160048d27007634b400280f11a4500260028d2300764e52002c007007634b400280ab090e349c662938a800b00ec6968005044e001401d8d2d116e00ac06b906d02f63462002c03b1a5a22dc01580051a32002468e80d720d9002600380051a323cb468a80391a56002468f81810766012c69384770091012e0039326809300ec696864f055e18dc0038d270ce6207440d824c801300ec696864f055e18dc00388b71a2a0aa483e82011a4e19cc857804b08ee002201cc03b1a5a193c15788b70c6e001c68a80510056120c0c186d71a3e0aa405f820101b2012c6938673001320741da824c800b0024695937d090600ec69688b71a2a00ac0028d1d053e3cc2004c03b1a5a22dc0cb8d150056002404e818102fa347c689937b0c85002601d8d2d116e065c0248d1d2726193c077804d007634b445b805100121cc4396903d04a207cc83c8d250356345c1e880390051012601d8d2d116e065c028802b01ae41bc7988d1b053e347c18a8c870e2a1d1c0248c870e2240bc0d8838904a50126004802b0135001e01d8d2d116e3454028802b000e347406b8073019a349c0248d2f00de121c3d0829f058612ec68f86d71a56168c027406f8416001c68e82391a2e08cc68c802b007634b445b805100e6033469380491a5e172c83c87150e8e025404b80d71a2a0024037906f1e62346c14f8d1f062a0ec404dc74501360e42037cd230416001c68e82391a2e08cc68c802b007634b445b805100e6033469380491a5e172c83c87190eae002424284891a4a34ac7e187bb09ee01ba039c0071a3a08cc68c803b1a5a014406f81bb0532349c697821300e5037e01d8d2d116e00ac0038d1d00a2037c6978049042601cc69340df807634b445b802b000e347406f8f3108de08cc68c804d0472345c1058d150b9641e481e81410de6060c69584890efa124c69381f51a51050669688b91a31037e0038d1d04663464105803b1a5a345414382a1053e0a6c6978d1f1a36172c0c081eb08fa013a003c0df1a4e0364389803b1a5a0504697864f116e014406f8d2701b200ac07a8487017e4e4c1058d17028a346498180071a35051601d8d2d0c9e0a1c9c98d150b9606b40f9870f207a097c3988d1b0f860a9468f4141807634b445b805101be349c06c802b01ea121c05f82af0556090c06f814c81eb037c6938d23007634b4078d08f21d9037e68a8293007634b406f807281df4e4c9bf40738826348a038c0d700d100ee19085d901de13dc01d8d270c7601c468b8d2f263a34a428a9081264e423c6918d1d046e34841068d18807703bc68a8009005630c401d8183030205f46958d1f1a26147c2908d2300e6349424790ad088a0e8c1b18ebe807700ec9c140ef801200ac091403b8076348c06fcd15001200ac0918515009f050c694403b9a2a01cc692800908123484028803b1d9a11cc02780cd005630c41da84111a523f1c83581231a2e082c28b850b200a070468d409f9d421882038c0df1a5a01c406c938880e3347432f848b00e234a43249393050e0ab415382ab1a3e346c68c8315075e0854394903d0e620ae412f8d170c760512038c65f091612ec25c8d1d272600ac2d18d2b1a2a221c0c183b501de3464026821501e2027c15682a71a3e346c18a814100e1027e04f80be81e30144029935081df34749c9802b00aa0aac69f93030462082c0a440df9a5a41dc9c440c1897215bc25d409f9aae1584301409b86be0e8c689406f82463442024c0db03a5002668a82930182002469782a11a3a0aac68c8215055a347c1538d1b1bda03040048d2f055634640768d13055a347c1538d1b06c206c404d80490e21002603787110182002468e829d1a320a7c68f829b1a3603d469183150f8101be0768d130182002468e829f1a3e0a6c68d8361053a34640d8809b009340bc1294009801203d46914009801234640c48c47044a)) (q (ReplayFast.packedGroup 6 0x2d405983a700ae01540298d49062e31c465c841b1de2386a65cc05500a6014465c831918e90c5e02b805500a6014469a8317062a31cc20d8e009a93220405a80b3074e218c36486bb1a920d044324d4980ae014c02885df1a9234d442d83f91c7204cc67a4d4980ae31c479e83f910b5351605a80b300aa014c1958419233e469c1d24d3f842a329a69ec05300a234e66f490aa9a6b01540298317062a3822699c56d0b4d31c602a805318e23be2697c569012d34b62d985db0b7d34ae34d911a9a5346d450b83831231349e48283811435349635686af10b5348e7cc86229a4334842f585f7184134864ff85df14051f063e08d0726123d5a68fc047005d34763108627054e4cca67cc3e101191f0667c87c119e92da624f84a516d133862d985f719c129ae904865682cf009400b87c70e1239620b2ca6b238905866a9816502ce05846a24d1ba3da2b5a68cc39b0775345e1b98a329a2b01fc0024829881a20a2689cf511eb610247b14d119eb23d842098f66845f08bc8234c5b815a32941d242b78d7e14ac62d86950f650ac615882b714e9343e34d869d17d126de7b984f48f67484c3d943b587620ed4709435786fa0ddc57a9089136d0cfe687833f12460d1c4a9433f867e0d5c4994d0f91be23b41a188e2852734e41498d3d089e38ea686ca0513120ad44e64d0981ca01840914ced9d763a942e78e7899c31e3c3ae879b0b8610cc10885d48ce301bc24887d089fb13f41bc8381128913f654f837d121d12ce1ac83531559062e2598670830f2bac1a58baa830b0d4c575417f89fa343a0bec17d030a05fc0c58e5082fb33840be81871bcd33866ef8ddc998b00b43114c8784aa0202640c1db062131f603c90e6976f2edc1f18bc697a316cc0e58bd08fc70c643f1497392e63ea2638c3191c4923ce1b988f2988f00146dd82611b8131066dc87c7074130fe5378a75261629ca595cb2b0a72154459a4b2b963e15145954c3d9b56001261cca2d0676287217ec3a105fa3aaa619c1950776416a618c0db09751c1e34f8706985b1a5426284c724a631ea603c3e522ca414a5f9c5351f9638dc2184bf18bbe16cc86f4bd18bc2170a5dcc5550a9e2b0254acfb90a5d2a36251865893fb3ebc0f347358be61cd24eac00f2669273e1a98aa484fb01d413e465386b2194a4b9d2cd18b5256e95b895a92b3256483d496583aa07740144959871225624adc6bf20124dd24acc38d124524f626181168ecf4d6407d80f91591194e1a58a9c8a8f356c3c0869d07be127c2a38e990b3e059c3b3464f9ef63efa326c64d1d02193c758464d8ca619347434935987e31043268c3c922f30742a58bec910f221c48f83591219221e1a9834b12a5220e4438882917322e44e5834f155922e61aa834b133d22d6256867491130d645d4488786aa0d2c4cd488395520d3c4e3483d86a62b8240fcbad06962bb240ed0f706e60e044a0481b927a245c49e8377152910d61b986e685f3176c21a42338bca08ca076c2f901d91f0e35991948f83104c75747bb82ee35ca372c56d0dc91cee343873a8307036c0c142238ade088a0dac27103691e8e12e8a8c8073036c01c47a18ae6496231ec2cf0c7901b60368d48831f130c9a3415d831e05723bfc48f1ad91df617c92c68ec718ac961447788ee40e209bc011026d1d5e3528c388eab18ac9754753907a22223a5c559250117fe2f985fe87a70f241e984f48e93010c7ef47478476181a031c015004a018c09047458ade16ba20cc68d21b103d607a8e53083210442058ce281eb03d43a28425083a33ba3a2cf410856337a07ac0f51e851cee345869304a11cde1f2854926951cd634c87cb1fd21d9433b88b48e67126c32c472d9dd23db2394c6e903e91c662be83328e2b1aec8e3470f8c661c92385c12d1be51c0616883be8dfb127c37b46f98afa0e3481b46f7a1be0f8491346f58c721232379d081077d1bbe34e8cfa8dcb158427846df8c76441a342c5711e260eea340c6350e4919fe34e92fa8cc73f4c281465d8d36177c2d98fb121bd190e34c90fa8c7744bc2df459187061f2a2c2c54d1ad103d607a8f528a4311d401683668a3f0734783447b8b821cec23d41838916220a0c0c18303021f4a100c2b3040110d62d99115086a395228cc6270c420a9c324448da0aa195204ec6390139120e2aa854f0a862f42240c57309dd0c86275832085470a8c6998d3488ff14ac072852488fb01142758fc9022911ee1748373060d03c617a839301e245b2003c32f06620aa40034479848211d6154820888e749c418544718ac21b3a225c62d1f15111e0e6878b0e6e19fc2e044398b6219dc814862287d31a7c2a580fd07d21a7c92843e98d0233ea1e3c3892095089e20080c8843b087411343c387c60f845dc43b39ff21b7a1c8c10909d6477a1b7c65d0da90d8e288900286c30d8447a837111e50d861bd837512690d7e1c1837d14890c9e02b92b28647338c2258ce0852734e4715428b85160a4c4ea4321808a44e41f842a380fa34cc6fc82671c150a56009802302210a4e1ef89ce851f099c1308ec885170f8c4e7428992b203ec07c8ac484c739ac6aa82631ce50a1e0ba803d02e509ee075913e84bf18bc3a142519cce100a127caf716090936315862f05bd08a62f2824c843b0874114424d8bde27ea119c5df0bd6) (ReplayFast.packedGroup 6 0x1202029c00d020e4b02028c9ff06a6266a00dcc93027204c46308c770033039409140178646314a006c0b3062e0ecc00c800d1eca1bc46d58dae801b006c1d98017001a01540298051012d01562b0881680370ecc18b801b003202d40598f650de20ea41dd401b876614f436483b3016e029400d8017001a015430084bb09f63c2c08a83f1107501561d988070af6204c27d4019838a0c5c1d9852b0fca006482e885b101222bc45687f91155006641b88050766015c0298017001a22cc403857b108617643fa90a110421aec2978d69097e0c3407b811110c233c402a80191116227c26b8131100a07143b7876b0f1e1e042e392ad1121006618b8837002e1fd400683b3100e15ec42188211ad20c3408886a10032392c80081e480ab005c41b87f5001a0ecc403857b104235a418681110d42112c41b83b3002e1fd400688070af642844108d69061a0444434886119e2222c05b80b500ae01540288649026633ac65d85cf19bd21a600683170766208435d801922e634d2430c3b3016e029425d91cb259d210e1d987f5221d20de29587e5106e0ecc82e8f0b001a005c08a90a1016e029445084bb107520de45288428fcb0ecc7f28f651972218441b87e490c30ecc7b288071b7613ea3fcc5db1fed14ae0298051012e14ac1d985610feb37743fa452b8a5613dc410452b876635143fc83b32142218435080b7014a003400c81e5001214aa430c3b3062e212680086c8907722640968cf08ff320ec05b80a5002e0034347830d022215c48508d6d118e1fe4295483b802e003440bc115102d20de1d98317001a4a4c2b883bf1eee424c79047e5876642840068017022a1a8405b80a500321f9444c8d5b118e00240f44827881e3bf2410c8490765201640285311dda0eca402c531062e0ecc7ea868f0d9e3f9440290012119201618b83b3061a0efc11d8d6d0da615b463847e3990604fc6fa45f9826232122f1d36d18f117763f18df71bf90ece40285dd062e0ecc35185750daa36bc2f182d3016e02942fc48119e4205e2402c3b30feb014c0288097102e13ac29543b38766014c0288017001a205c04b81150ace4c048508d3d0692421a1d9c5dd00a601441d987f5102e042c401c567012d1fd61d98daf062e178c16985dd016e02940298051002e003427d91dd0ae2355440b86d5012e0454275852b0bf318b425c452b9a7a015c0288def19e21024210936c876736bc18b85e305a6235c15780b700ae01540298017001a17e48ee832b08321afc41b8817070a14ac2bd81151aa613ac2ad83b31a7a30c420f8dee8bf317e445190a11a7a0f8c46545f98bba36bc18b85e305a602dc2c6810b186222522eecdaf062e178c16980b700a6014400b800d0bba17e446b88170222025c2ad88b3186220ea2fcc5e3062e17e42ee93011b5e0b4c05b805300a2005c00688170222025c2ad8c31069221822fcc00d002e17e22eec00d002e17742fcc10f102d177640b805500a617e41958e59070a07142ee8daf062e178c16988d711964c2c46945dd8166005c2fc831700aa014c2f1832b0726055440886a71b5e396411d81c50bba156400680a51b5e0c5c2f182c701160b4c02980510d8a1edc3c587f5100631bc6fa81631a85200e02887e9826604c464f45f9900634942f183171b5e0b1c16983490fd2209c42d88690a8a0e0c2fc4803802e003408888b110de370c18b811b1b5e178c16980b7014a014c028809709d633c43fccdcd0971178e45e88210ff2178c029805110064c0469745e3917a2084029805110060d244028e592602025c6b6856d0acd177618b82d30bba23242f185dd8bba17b446748c9862e0b4c4644803917a200c4104ddda12e038c9674dcd8c5a15bc68047fb8b66459a3fcc34910091fd63fd87f521d61fe2678c05700a6014478190a519e238ca401c35310052256459805300a205ec252849f11ae46bc44a4dc380a601446974dc1a6c21eda6ddc57b106d36be1df83169133015c02888991b9a371c2078c66917b0d6c45e4c7b821631ec34a84f09adb0c5c00680191ada34026d5cf1d07753616110821b1d8935b61df827703c935a602b80531b85359e3188d009ab7003400c81e69aab01540298e229aa718e44694d49881e3a8a450c8070af614f427d9173102720dc84648098d4222840f983451012006c00683ef10260f8469e4d4591420c5c00680191a6b31940f24cf1884231e236fc3e30b661b7a463cff1062d228618b80a500aa0b4c300926c910315e436a48638d2a4342425c10b268505c604781708bc7178c46341bb811206ea41bc05700aa014c20c8dae8fff042c96a9342862f0c5c440884b10c620dc18b888100ae015402980510832467c3ab92871b720d6445888d307f2159c08587ff033e32540998dea90cb1a748ad4863906e0c5c440805500a6218c20c919f0eae0d6402b805300a222c4469854307f233c40998e3490c70c5c440884b86b20d044374837862e218c41b884a90c70d2c44043179a8a34d418b48578b660fe42df8ef31ca90c5e18b8881016e02d402b88a10c021924434886310ca417431c885b0a860fe442b85611eb9218e05b80a5097621864308dee90af218c02b805300a2006c00683f110ae0f8c66f81331c5134d61a088809973158478584fa91430d044504c71802e00349498110862f))) (q (q (ReplayFast.packedGroup 6 0x28ce1bd8371146522be08588af1fb53db649183831441290e1af894a9293290c1c189489ecb2bd41bb89229ebb43545ac493b92763d742a290d49ebb15145ac493b86fa0dc42a2893a9eb73d6c5aa837712893d6e1be8371126d3d4e31a808526a53d0679e8cdd081e3ce2796c48b0f3d33ee1f18b1296cf0f8c1f08b6698b702bc62d46af8ab2190a33cc6950f42074e1788c7d03a620ea25fc6990f961d9437387b70d8a19dc33c86af097e492c8298cfb01f6249225fc6af0cf22c9425f892c898f1a5426384c501692a6e1ba837f153525ee8f5837f06f225ea794c2c704913c4e2b8928b028d345e68b8a0f06ea2a4268bc37f1a2d2d861bc837316c137b66f691c9237538ae8b78a0f06f62a8251bd22d24792406480893f070628da480c37506ee24024a0c94122962ab24a0c37106f22a6a482ce2b12820dd44824e2b86ee0e0c51d42e39c5609d613a82e29413049498a84c721a1242e8ba83ba91df282447783751215246e48d838314313b167628a068bdb17b492e4f0b8342167a739d12d07020de44a74afda62a025a173c2e715f9066e1d0819a9c9b2fbc601477ba1ae1dec0a88257017d388e87890ee9bc7004c0ea90c69a8f34dc1234a279bc60dec1b88a388beb17d46a38a271c992d7e7398b5e9be737cc711894c91b73a04471837b11b52926524890306f6253a524c37d0706292253bca7707020dfc46d4a7791ba0e0c4ba42a985a6092412390b905520ee250fca1f06ea0dcc5034a1f943e0dfc53b4f039de2077c0eb8ed49dfb30cc1dd81990a5d3be634a82f30a493bc61858311020e20ea776c199032a149a728ce51152e0dd450b4ed59076014c18647a3a6e21e8c9748a0a9d9b0d241ac89229d930a7c9014ec786160c346dec20d1b79228617888a094130e0c1bb8a089d8b0dfc1c189089d7f2d2419e8ae89d6340940d5893c9b1318d40714a1b9b120dec1bc8a1a9b13292c1bf8aac99df497c2d54cdf86920d4c54449b78b1226da62ecd8918ba337c20f8cee9d5f0d649764e8786923a1a751c83b18fa0c32743c3531315388e1c18a4696c72d8c1b8837b14752d8e525837516c5349e6938e2307062472740c38306fa25ea73cc38306fe242a739c37106f628da734c2cb050a39967f582489ca70f7c5e44e5186e60dfc51b4e4f81560b7a71dce7f200d0a8615082469c6f4a440884e2b807e010c0bc4e298d26001a711c2ff06fe349a391c3bb0b521c8c2d74e1b814e0b72705c353133d38261a9835b1321319e1a98e08918319ec20d84131182319a704c359154135e66bc8e6902c63aca701cff32562188a700c6bf1e5125a60cf89689bfb139c36a4df986b6238a258cfd9077112a625884a9017d37de1a98aaa9be70dec1be89009bdf15442a28bd496bf291c1ba8b5e95330dec1b883791472335c54c4ded86f246ea6f1ca4906ea2d826f0c5b70f65324e2f385f3192622226efd12f0b890d361a68ad09a4b0ec42cd436186c234941bb8383145d3776013801503c9370e971832a978f005c5e34dbb8022023a6d7c2ab24d935b61a9899c9927324c7f885fe9ab7130c29741c3838618924bccd5b06fe0dcc4bc4d6986a6346a6adc98d06ea25d26aac0a70156163a6a9c0a724350146361835b00a135161be893a9a870dc45484d3d866234d6176812301ca0c3263ec10d18f91c3e13f870f050134961be836099e31b4c2d2866c99d718c48bf493d831e24f265cd34509e124f61f7893c993f164c4684c938d86086263ec105005131de16883b698e30d4c567400d820600323bec77d25a50e261c4857d0db92d1e8fd833d168d1cce3e987bd0af61ba439988d098df039c0884c55900a015221cc3850871314e1ca8860916b18c445a49b78ada26da616c55b127926de2ad85a8933715c41df83bb18ca3c740cc819111a244c40ba82871cfd2596044857702e91a16420868524e5256e2b78de291af13a4186470f807e079a19ac2f50e1e0d9c1b48ff3224e0cd206fc07f01bd234e34d9010919f1a8c465c5751d51232616882c1017d231e99585aa917b04cc0968c6c9137313409982a2852702dc3144017852604cc00b889b0892113c62a48b39a1610f60998e44848710f4618400b848a002c12148b1a5ba05ca457c10b25a922b67f581469157180c12448a591a202fc06a81468e6f064439b88d108be401a451c19102e5228614a830e8123034c048400d801a26da44fc00d18f90ade00682b68f6700343d94749801a1d2244cc00d185922560068964912300344ad42fd801a0bf2342c00d0d09222e006917c844f00341134391801a0e420dfc00d037d09ee006827a80070034001486f801a407a067c00d019d21a6006930490c3003485942bf801a0afa42dc00d1d990e56006839490870034952483b801a4afa253c00d094d20de00692b6904300348c24817801a494a409c00d1ee91c2600687088e4700343914809801a3f42403c00d1f5902fe00680be805300340144805801a3dca3fac5711d511f962b18fe48f5f073423d4737a656234229ec5ed07ca14f4295467f8c6a1d0a309c3e50e6e14f633b8679209e16fa295d19d21e913ee35281f2897f154433f44018aee4c321d9c3850dd50c8e30986d4862f1a5c05bc00d080102d600692688167414c897909e814b1ebc0fa40578b3e1ebc7b8405587ce) (ReplayFast.packedGroup 6 0x36e418686930eaa347499984578f4a11120d7c01b035e181c8368de520ae41e40238deb24ae17a41068ddd218a373431680b70c4e200c5fb845718bd379600d860720da41e402386a50c5e076483e8ec1198e17a46f2830d17ee275425a832718bf317c68550798d921b3c34784eb061941b6303801b035e351483685e920fe415c1068ddd1c4237342b692d7021a431405b880320f141fe352862f1d82331c5fb88b2a0db181c00d84710d921b3c9aa84b50d1e1a2c186810d09d2097c8628ddd10061f020d7c01b0f8e07040d7860d20da13ac83e81c124ae0794862862d0b7249bc31384570f3d41f600d84eb0d4a18bc0ec8ec10bd232f45fb84b507de342c1e48c5ea0db006c0d7860d20da37742018e211b9a41e602d87c0a0db006c352862f1d82331c6de41af8f8e1a947f286bd09d2138c7d7825f035d418e3788e1aa0bf1a9472e9063077140662f78c0e98f3429480c8c78a0af3294000505384321f8a258cffb0961411682883bea03f199c1df4e9ba052326480f813118f33a6c63c4e218ad236f22f1c5e31c4219b22f1c6ff235917363f185cd0bc53c0665287f09bd7011c275802e9bd30ffc3e04bf58ab22fd26dec6cf0bfe36f26f2c57307ce40347514dbd97ee414a663c5690d921d0c46bc68f11ad32f627683e7201a31f221ec43d17ef15645fb42a78ae611aa00dc6a500360a9c185905706210a9e807801a84b30fac1f883cb0c5a42f401285b70c4e0a9c12c4c518c5e450212cc25b022236e200dc3bf04b20b4c163801b1cb2228418586f106221a4c01880151b7a0eea401c3ff23b218a200dc25905a608ec00d85670e96086482245e398a232f42e48cc68b9b1f8c09f81331bd617346f2401b84b208ec88786c90d1e0c340ef81110776200c16982c703ae1a2c6e680251b7a0e5c20183eb1e0237a43f1801b081a178a6f4cde9084e1f8a6ded2e51fbe1c347c3480384b208ec78090951005348e1f5885b1c190a4e25c848b10de02c41494ccf9f7618a260ec4b5030642f212ccffd04b12f165e28bcf17da333c60e4259877e09641678d231e02417c4014d239b7a228412c862b18ca0efc18586f10cc24b946914dbd84b218ac63283bf0cc236f46dc830d1dde348e349862284b3348c12c90789a47183412cc25920d9330e1078cc284b3348c1778db900860444073825906d941ee015862299e712d43e04ce799ce428c6794cfb99f62c62691c6071a4641e63a585670bd2411283bc2a704b541d67718f99005616dc7da4ee38c46189403d80b69a471b2484a868b07760efc70d8fdf1dde18bc6914ce59ea23d242168ce4996332c477184151dbd3bd602283f09c4347643cf4e0587d603d2666c40301e931462e58c508fab0c2c17884788533010c3ea429185220a646664c5d98ba0c6418a8e2098bb381477a47e38fd21f8a413c82718b941be30386cea0db0c2c34787f2a0bf1b243478ec6a0b749541f850578d1e1a4c01b8e36a0ab08f4722ceb502623912829cf511a1646b42108d991ec5413e0128015022141260188310887b342c7a884211ec64e6c093843ca08b3c04459503f8632391281dc29f26560ea281cc6c30c053c066a282ed1fb93bee2438c309d7b101c07a4cbb9cce3ed49124225844a088410d8ebc80b7016c1df4ca9995632bc2048ca898bb330465d84091979209e4138421082a3bea413c8271e0111d6123847507711f0662e87c0a05304cc80c90a4a03f42a485250198842103c719447988f20ee280bd01307e2009408890010621404e02280470621404609d8133265205ea62bcd4f18ad2fd62a189ec80b7036c02d417f82fe2fd2805c7131f4e0434188500989d63eb61f38fac97ef15542a18bf6a00b15cc263848109e20f9c08281d301693ff6820904706213fe625a80f49fef40043034ff3817a02ac82f4e5d9ffa1c841858e5d06211bde25086f69fc330c41df4fdf817a40ea7eec30b061a010c7d24fd387c6488c8834fd18156101269ec0450066009408841afa12a1af417681c11cb206bc0f2839b046234f27aecf5d06213f2e34e87b10f1e0f8c2df867d1b1d3f1e2528fe097e712845f94e1b877e0eec78e829f1c353e4611892d09ee3176c6bac5b3180d2fce1ef83f917e5113e35586ad17211126224844f1ae93db61d786569ecb3e447b88a78924324847b24d219a423db27e1c075014602bc17082809f83130c2404fbf868e26f27d8c36d26de3ab27d6c1d3061923fe1bd88fe8cf319e41864fa18ad61492624c68f0ad63be2027cc4910b6013a68fc6ed0216347c3ff4f2ba3423cac0e48a0a9f230de41bd8a06851b0a349834f8b86e20dec5184b55947e0dd45aa4f8183b60a7631982cb04fd05c614e82088253049c0949315014e05c27bfc6a524f924861be8371124134861be837b11e109fe13f8285005a4c5a0a7c125029e049a4b3c5b323a1184e4b3819f22a62e820e9c69503a515262a486128bff17fc690444786fe111a73cc3751cf131ee2ba8c7a913305dc44c4d0f8d32343a3d0c4c50f410e4627183908dc71a6c3e5404d809a1b8a6fdc2ed1bf53dd634c91d49ee718bc9b44def846a4d8a4b5cdef267d2186107896a86d70dac4304f7186fe28824b3c94d034e259a584c1a116113d7602280309a8b4c5497a812496af43546a28f5c946728cc520837516ad)) (q (ReplayFast.packedGroup 6 0xb4c167836f1cb21f1c24cc2ed1d8e1afc35284c305310dbe1df836f0e6e15e468083eb0cce217a1b7c737077e006c1679057058a0b4c35284c3120202ec1dd8f1d052236e402186e105321a2c1b783fd1d463ab40db436f920a2fd424c852709d20dba5fac4971f6d2416247890492030efc16982d7059e415c16280bf186624046bf49d7917a19ea4e9d013064d240648083ba928f37747dc4905920a149a480c105021a0efc16782c505ae415c05f801b0e6e1a941ca8901128e089c7dc802725c9251e169801b1dda241640886090f8124062968ea909d23bb239bc3bf05ae1a9439b921900360eec78e8db924321b8448084e90ad524066b292b50a4d0ade35f833103660adc7e28e672591235e7dc80f49027204c42fc56b075110be2b88dd5085e23422d4c5af0b52036c6ea84890971212e30684cc9027130c425481189d64be23a3c0bd01560b7239bcdd5096910be2c485871011084610888c2885314243e044238f3e32fc1d4c3a909be10bc211842919c51c268d68d4f1aee315a067c709019e103c2108f3a8e133cdc66984151e6919ee0d78c82899b12d438441638cf6230c2078d4d000a13340b18d908e130fac26f444d889a374c6e244cd9b3e103c6d044258c1233ca1d4c4df0752109420e8d06875333a42158f4c864b18ac67b42e381761b8215dc4631d421f0202dc05b093e12944eb405b93ee12844e9401b8036016c80783108037016c00d810720821c047d342919cb21bc41d4405b8036217c200805a81e7066439b405b8036204402d83bf0ae20c44171814680b7217c1df829100b639643a3909480b7006c083810110be0c94408856107d60eec1df829f0ae2210414886a501e60c2413a817503221b5413b80b7099a1b2434682bb07521d0402d87010e12204c22183da80b7016c67782dc899b0efc2b086c704760efc2b886d50d2e09dc6ee84cc81e70eec1df86f106164a4c7909007032203ca408c01b064a158c2ba810b1a021ffc8098811077d217e192801b0d4a15a44208571077e159c08587ff02f2404c93e90091e410c9619284730d9e0a447fb48559c7a38bc63f432580361a145fb8325052208643fe482d82ee042c7d6480382e209223fecd0b027e3ad23d2c3a302e913c62438fe089bf339426f841f0842342a26fcd03084e3d8a192c60305230c9400d829109be13c42f1d1cb07d513c620c817720f21bb4804860126d6495a26fc01b0ace15d41f74291864a006c26f85e3021631ec14884f08bc70c946b383ea89bf0c9400d84198aea15dc1f54325864a0fbe3528ea8864b006c2ba85710ac63fc41f78c65064a006c2ba857109061b4c6ee85e287df3fc419283bf18ca19ac6ee8ccc864b39646a280968523131402391af07dd08460b082110be906be72084211c6105fe4d783e1134d033e66a840919b1006e00d80cf20161c047fe40cf835e3fc40d7801b05221ff420c9013019e217c72c830b0de20c4412487ef05e20c9c41d92e509d60b0416883e710061e7a067c419035e006c0eb80cf0fde27543e38dcd0c5a32f2067c1af0522006c20c81d7098e05fc12390131d4611d401286a505da0c9406744c7a02601ec1e58ea282ff06bc0eb841920261e9400d86a5098e1fbc751802502fe0bbc36080ce82ff06bc3d2801b0522106416082d1098e35143f781d720263a8c1e483e7043216dc01287fd1dde18a4401879f09d61e7c2988637055e3c6c26f901102fd200e9958292898f06bc160822d03ae1064809829100361f1c401810509d649bc77790750c5a275405b86291e5a192220cc1af0522106472c830b0492091417882c10411106614881af00361a940ef81d70832091c23a87c705da20b4082807b098d20b61238855004201d405180b108060a9c41648558f8e041417686a5098f131c05b8697064b0c941dc4419835e075c0ef829100360b4420c807b07fe3a8c2218441105b12e43e04419835e08b40eb81df05221ff43d2801b0d4a10643f784c71d4616dc1ed874125ca0bbc95044198f8e04144018eef08323464091441985da0cc420c868b19921d041ed8ea2900745b41c98dc2854f18b415347fd83b63ca23d2c291035e006c88284710d9242549aa90792226077c0eb84b50d1a1a2c4168d451d4637a404983db1e4612d43f18149029a17942f78bc689bf1aa43628fe90f7a241448086e922410a4630182910036137c18884eb08e50a4630181af0416006c1d582ff0d864d5426f8e5906161bc418884731a8a1fbc34a869305e204342748561096a3a8c23c825f0e8608d497282910e830ffc667429187b631e4413861120520c6465482910e82251a26fd001035d10f663c9011025a21540bd41af80361a940d78311087a18ac754933709d213b423986091b7910f600d81af06220c2c34786951cb2351430391050bd210f4275905f043a2fd4459443d835e396430391050bd20c2c34a801b09be045c21e44df835e137c3788607220a0c2c17886930ad2373402d87c109cb0ffc7dd840525b218a226fc1af1cb2181c88285e900361a943178ec1198e10f20d7c01b0d4a06bc3158ea909be13942768db9061a1a3c34982f305e221a46328d1c89bf06bc00d862b266e1a9475484df1c421d5636488d70d9d137e304801b035e1ff46328ddd080603d431591af0d4a3aa436384df09d2) (q (ReplayFast.packedGroup 6 0xb3c1dd86a5058a0b4c378830b05221a5434786931dfa4cbc75080c8800f0efc00d800120ba001c02d81db0bd218340f0895b0d4a09b413b8ec1077605fc6dc903b0632108c28a87e282ff0c2400083bb07d6006c82e85e90c1a04447ee80e706da40ec3f4867a80b70efc82b805b02fe0c3417983bb053e0b7405381211afd05fe00d80010582001c1dd823b1b7205fc81d84a7032a35fa0bfd02502fe0fac2b785ab0b123c720bfc3a90f8214546bf405b800e415c000801b0612016c76380998ab615b4391405b8002006c82b800700b60c247ee823b20ba414a003c3bf000202644ad80070036417435280490c1a17a41f5817f05163a7409f8ce88133418c003c0070fa9016e00d86a50ab64014024c55b0ada16a2003c2c10002006c82e87208003006c35280010d761b2c36480071cb21f1c0e082ed052a38dc7ee927b1f220cc2003c00100b6001c632801b0d761b2c8b98ec705de1a4c34a8f010c621a9468e8ea1087e074c1df402f9b560efa003c00100361b2c35d86c900b6181c0179017000d00be33f81db0c6a45047a98048800f006c00086bb0d92181c02d801b0d761b2400390010de1001e00d87371fc21fbc35d86c90d960efc1dd82c105a208ec7cc8f1d1c3a0c4418588a11ffe066434a869325ca11947b7852e800306d463280011cb206d40ec805b0c6a335c00d86bf05da07043e386a5005e35c404c827b1fba001a04cc075013240320dac01b00021afc17681c10f8e396402d86a5093206d4169918d235e15ac7d283991ae20adc198802104624b2438441b58002016c017801b0d7e0bb435281c11ae239640eb862d0daa411404c814b810a1eca04cc07b014602c40608464810b16dc34880b70ad63802017c00100360bb40e087c700b615cc62181050c5a403405b4001877e000404c805b05a60b3c82b8ea1005e0c44186905113a606d4232402f80020b3c169805b013202148de802f0086052c0dacddd1cc1052e750905b08c900be04c801b010a12c2000c099010a016c23a80011d4213c40a58311061a1a4c4e98465007e2fd401781b50c6a189a0a5c36f0c16144c021814b10bd0dbe48287d4800301e403a8ca5000203441b744758132021402d8efb0cf215e4188830d20a20bcc4e9846507a2205c23a457980b6021404c8efb1d42144c82880430af119e6007807500f615e60a584648a27006c258c30b0d2a1a3c17144758c1a217a04cc3bf010a006c04c847483a70b3c77e88088133021404c8ff1059e074c1848ec688eb312418644258d520232121c7471861074e00d8c490615026604280990432180c2b592a91fba22ca04ccc490035021602d801b0ae6359c121842506de3a840e98085061a274c7cd408580363a842b98d670d4a043408280851f7241940ec8ff2810b15cc1f38ddd07fa11d404c80850011074e2b9836f00360c2c4e981d307fa3f8423ac62d08c50dbe652836f00011096121805b0ae6359c00d84c30d4a1fbc80290090a263f5c08284250e920c24733442586160bc4301847505821092121c05b04863c0433c82431e02016c2b98d67048617a4082860b09624e6c090860b0fc512c63cf90090f810dbe31a900c8487016c2b98d6700361fbc80290091fae041412181d7102e180c23a82c105a21f049cd8f9f024221bc6ad868b24f1090e3f790052012006c261830b0d260bc40e9860307b611d412187c080b7006c02d8e5905da1afc1b786cb212a3f74198823109610dbe00d805b0d7e0bb40e087c71cb21a941b78e670af24b342b58e371fba3ea22bcc2ed0d7e1a9473384c3020a3ebc832436f86de180c1b784b500b615e43e344ed85de0efc1dd8e1b1e3a0784056883a835f06bc110821b1d85016e02d801b0d761b241b784ed0c0d14a635d87f289db13b402d801b0d762122276c05b00361aec364836f0c0e1b2c1888031002a0c2c34988a10de211e416082c704b61cdc7cc8f8680b70dbc25a83bf00b60b04276872103be08ec2b5842285c715ac0188015259a3ee4171852889db0efc02d87ef09da006c3f881d703be3a8c1ea83c906de086411d84b50d4a0ea428485150612275a3f8c3bf00b60b041b787218c061092276c36f096a13b418c836f0c0513b61b784b50c0613b418685798f8220443cf44ed80b60efc160836f0c0610940eb87ef03be3a8c012801b09860b1c25a86a50d1e1a4c17793330f8221a43148f991e3602ec0908d5a884b0c2c12282f104110c661f587c0843b230c10d85f4835f32bc1078cc080b7016c62b417f86160874178872080b70efc1b7805b062236e41868eef0d2605fc750894704ee189a0bfc05b06220dbc18682f30d1e0efc00d84c30d4a10942bc852504ee37f202dc36f0c160efc72e84b5003617a4276868f05de0bc418487f118fa087448083c900b60ea47868d071e9a14540d7831902fd13b61b783bf021a041430584b500361a9418584ed128e07648328e670792144c1d449478e8e251a276c36f077e1a94212857909da36fa62bc36f109715ac954884a97eb0c44482c1d70c0611d2480c1050986149427584248af3495c212436f80361a941b786bb0d9645cc2bc82ed1bf63f7426580068af30dbc00d86bb22e61b2c1df82cf1d8e415c34a82f305de1cdc2bc80151bba424239bcfdf077515e616788091f723bf21b7c01b077e) (ReplayFast.packedGroup 6 0x131c2c583a10a0e162c01781b50bca1934703896916190a8e01281251afe009409285b70d4a0c2434b8d2f03ef162c0a48097036a1b1c3f1404d800200dc0eb81df1d46009402682ef03ee098e0bf80a701d107de000803703ae077c02682ef1b72016c35288051d4616dc34b86bb0c06414a0abc0b9014e0b7a074c1571d55016e96e81f706d1013675181c5009a0c340748d7f02fe02a405380ab04b6163c02d40e99d461e8404984b5061a0d84012880502424b7470a80a7201603a4193851509e503a61d0913501d2352c76689330682254a074c06d07ba0e2c4ac88c11f6501b61d0816312b2033a026cea30b6e009440286a506121a5c35d82190c0601343f1817f01b202a4055825b0c920adc7b784c7005d013609085170a46029c9cd900b0f3d00de188830b01d21a54347804d006200dc03691730ad62bf48b982e31f4101b60268311006200dc03693150ac6025a036c04d062200c401b801500021bc418582f10d261a3c34a80e904c602a4055806c84c705f409092db039f02f40cdc2df245d05f605c80bb00db096c3248f86809b0c2c18880e90de20bc463e815b021a1a4c347869500021a94026862b1a3a110c220817d262a162c0cd888b00da02a4323900b0c461bec120406d81260e8412d8209001618042b4806c82fb1a9418586950d261a3c378862b1a3a14b41888ef909d23aa208cc1210b1e356a026c30b062203a437882f118fa056c086868f09da02a405380ab04b604842c7849900b6043404986f104b600041d0804d012e3cc47ea806d86c22fdc6b18e83147e29a439a8a46809b1bc412d810d012601b425a8001074205f463e858f0782082c29884eb041219242028e9b1e62141c08c89590e2e013473685dd160d046608c81310546384c7138e1f076a20ac23b41199cfa3a543288e8e809b0d846f8838b0e2e0a8c09881cf0d36098c18d804d0cba446408c8bbc8a0f05347038b3c89e338940988e9280b71a4c347805b1ab513b680584ed20160c2c18886f105e21a4c3529315012e13a427586d50c5a12d42728e9a89db0c44086830b05e21b2c26fc6031006002a258d1a30ddd126634982bf107506d60da814c88eb3bbc83a445b84b641ea217cc47025a350470b82611c1d0f3635886f486df33243d943198b6e3b8c7da8648857f110470642b78b6e18a214cc69b0d3a2f9a13bcc1104eb43ac607424397d6152c60d41c187ca2fb20dac1b502de176c5f741b582de176c601417f8e263e9c01b8310801318bc14240018012403c000402f9072006c0988ea508123a7200dce31081238e2004c3bf0002398c188400180360004017800907760e6c1df884105da3964352927d04ee090c78185b7242500260048c65001200bc3e3801b0d7e0bb40e08e590d4a05fc73b917304060a64285833082ff00bc004800114c64aa42b5817f1fe217fc3fe417f8c123fc4004c02f00361afc0008a6305da0704352827519ae35c40bf80a3016200240da82918c0e42520bfc02f03820bb400d86bf0002298c35282751ae2335c0e98e670c0e42540bf4275805e006c0008a6305da070472c86a50522007c0f282750d7e35c405180b1097600842b588d6852300bc0e082ed00361afc0008a630d4a35c43e38e5905220a64101869106624af428d8fe502fd0a4601781c105da006c35f800114c61a946b88e591e06399c0bf8275a00242520bfc56b0c061c22017c001003600bc2c683bb077e417442086a524fa10bc079817f0486256c0e98277057e183437883fd20760c62121c6a510820efc21783bb053e1a1416e80db01a623440a385070a1e0a64148417f800200bc1df83bb053e006c2c688411e061c0401284c9017e04842c383fd11a214bc253886f0d160fac93c409998ca181a017c02f18ca02643f78f008133006c0bf802f20c20264303417f805e000400d86a502fe003c01080a301621fbc0bb80090c1a0fc4409417f82fe0efa0e9cef103b2078476a417f805e026400086a51c96212c37682770e4902660008f0303b60b1c01384788093129458e402f805e0efa01dc68f0d2a3c52017c001003600bc04c804905a60b5c01d830d020e416c0bf90610ad61a9440987091aca15dc6ea417f805e415c02482d31bba000401d830d00a606e404c810720b6006c33583bb03ee025c35285091d3500ee017804905a6000482b83091bba20ec01f803b05de1cda01dc80900760eea024d057005e0264000801b00920c34083817f20b6090c29481b58c1a204a0bfc00100363c0c11d9061255215ac266862d0882307485e8f95079a1e7a024c02f20ae02640248ddd09d904be7298be680930bcc347801b04761b240244099800215d408587ff202620b413a8178805f415c000801b0de20c2c77886950d1e1a4c17892e5005e02641e880c881330b4c39b81d2805f0004185868f0622040482b86ed00360124364860700020c2c00d90570de23bc417892e50d260b0401783fd00b70f443248628805f0c2c347801b0de20c4434a83bb03ee14bc0cc802e80931a3c34a92a90ad63e8477d89d30c06137a000c001077d001e2ad8c2d025e24f2000c0070002006c35280490d7e0bb472c8fdd1fb20cc2024c55b0ada30b4024845b0da9001e1df8007059e0004169805b0036415c04c83bb1d8e0bbc1848f1d186635fa02dc01b000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e4141846b0c3a05041e085590a9e2f6a0a0c3a112b24a6c2ac8d7902821b5c09f8eb682fb01b40be830d0d1e3f540be8311061a077c41d81d700da0ff422c8c59061a0bcc131812488b33164179800102420d8e05c845885c7049462c417d87fa413c77a806d05c6025c1fe904f02fa005c255806d1fba4c5407286950d1e3ee429242e387fa01b4171417d80da03d41fe904f002e4b342d6406d87fa01b464080f725ee1a3c29880010742005c0be905d0d924c544ad85d903ee0e2c6f8847f0b6624e46038f5a82fb32040ed8f5d1f0214c400083a1002e159c4ad817d06c61694067851503ed0d8e298817d074207dc1b188c70dc105f61c5929b0be612fc7bc89390a7a3d6a036c01702fa0c34179806d20ba11da036c17d061a0bcc18881d703be00a4349869507fa005c00086a50ace35fc090806d01720fac0f9845982ae180c6a3406da5ba145409083db014e022c03685a5210a1164754932a82fb005c0be905d262a0ff400083a103ee00041b0853107160ed47e584cb96d64a7223fc38b1be20ed49a683878b6616fc5f883e316ce2c4c1c38b7a82fb0ff469e83fd002e11fc0be80170ade1a9431690851d363a84231417d852a3f741b186e101ca1a4c8988111002a05f223fc3fd08fe14c40008361074207dc24cc38b253617cc25f447f852a3f7437080e50d2602ec0888015088a0a8c0be43fd802e0ff423f8863061911fe00b83fd08fe282404b447f87fa005c04b89b70dc10ff600b855b07fa0c341798477824a35fa1fec0170ada0fbc08283fd0612005c2b0855b09c6043435280b725410ff600b8561021a0ff418540178002005c0518ca518b605fc73d81f710a621e2217ce7b1afd0ff617884de8783336c09f8e9085c70b8c04b431b8d360c9c2f787b107861e3c2e242e3852a00047ee86e106120132164c0d902fd066e278809f0826107c79a409f9c3e04c4747404d8172029c0cd402f8152082200bc01725ee076c640862f0d2a1a3c34982ef00123e0401780311eba005401e82850592013404b93150dc2420c23f404d8ac6013404f82e31f3e398429742e388ca3a8474d409f896a3a6c72d809e83ef07dc09f813118e907de6f38133192101362b5856300021454370939b221e08d41d080cf104e0e2c4ac8315009a32646318b0707c62c82026c3b1161100be00b92f70d2a0bc4640810d1d46076c347800905e61a4c317802f009a049404b400982fe3fac06b8008809b11fc1e8803787fa1462017c017190218bc2748d00802f013401781191b2601340178119006e077c00b80dd061a04440738fdd03ae0964000842f25520464088802505c504662b1856b0d7645ca017c03703be005c06e830d009a04440738fdd0c5a075c12c8001005e046421781df022203ac01282fd03ee0c6c1e041f78d7611fa08cc04d2552000401b81d703be096400b80dd061a3f7408c802f822203ac07380250c5a158c2b586bb005e0bf42978f971aaa1c4c74d40dd85de20ec10b8498802f013406e801702b71804887401781ba013401b81df096a005c0ad81f708060f02217ceab014e1c4c04b43c18906077c0eb825901ea05fc11e8d531a2206d468941f7804a0444938830c82b7037473b8017806e12d400080dd03be024c02681d704b21a942b186bb02b607dc41d8029061a132c07392910b62005c017ceab0176064c54a4017896a00040ef8093038a0e8400b817f047a02ac7dc802f076a10bc1e08612885f3a3c2098e8a878317bc2ef8b4f06822eba1dacdf10bbe0e2a00bc361096a3a6c7dc8ea1017a02ac16f8d470bb20c9c00b8bc0864f1a6c81942fd9f72396c75080bd038507de0ef8025022235fc11e910e82b7158c96e8fdd026e145417783090242029c389806c81bb00dc0ef809303ae013412c80010ad64aa406e862b03ee0bf40ad883b00520c3407392a90ad60b8c75580a7017648643898ebc85c70e84171415b804a04440ad42fd806e077c026856b01ba18ac0fb92a903ae09640008263107600a418680e705c60bf48418eec85c70b8c18dd0b7012d0b8e04b8f9d047a08bc9648e8318ba344c58585df1619098e01285b702220c346dc868f05460f4477c41f78d4a3f7409b86950d1e1a4c177883b024a3be41e88d1c81bb00dc02681df03ae096425a80dd255215ac08c415b98820c3434786951b721a946bf817f1f3a08bc0548e8318ba4ccc2178a20823308643018e4481bb15ac7ee883b0c06018c1d4404d806e013431580dd02fe3e7411e80d90ce90376026862b02b600dc0ef81d71d4616dc40286a501ba0bbc34b81190d810376026862b02b600dc0eb81df1d46009406e82e282b71d0c3008754823336e400082ef0d4a009407480a700b6098a06ec04d006e075c0ef8ea30b6e0094000815b03ee0a8c263844308820f4404980dd061a01b43479219023103760eb862b004a077c40286a50612098c05482d504b603746a3865f1dc50a8e31587630c41026e42d87630135098e2db80970a1213ac1ed8e9b0886110425b41f78b6e009435281210172029c05d825b01160afc0648ea1096e131c07a806d06124af2026c03703ae077c75185b7004a201400086a5009a0a8c177869704c6009409281f7004a0b8e0928d2e8547075c00082a302fe3e7411e822f01b202a4055825b004a04943248405056e) (ReplayFast.packedGroup 6 0x5401280270036005c2db80090077188415b86d30c5e096c05480b9011e1e92019c38b099637c4127869b0b66130435b86831af9002625a8033002e0f2c3ff87c10076076c004403b896a00041d0803b033605f479a841f1e7500ee38b847f06ea0dec5ad403380c60f2c0198ff9047a11ca019c063096a17641e580170ffe0f5c0008025074214c4363803b0066320407b80cf0716132c6f883e322ca0e1a01dc17f0ac6029c6aa8f4a80671a9403186c707b2005c1e587ff07ae00042b18033061200ec3698173116209fa019c025004e01340198f4a80c70f2c0318016813f324c35488a71fd21edc5af8a33233a027a01dc4430b6e0094013845b0172048401d40638ffe12d4301856b0769006e00b801b0816018c2bb92cb1e060f241b140638036396c00b801b0816009c1ea80631f020a8a031c01b004e43a400b806307aa005420584950d4a0c647cc8519080a1b4c31786bb011e05fc733838d0481018e301802721d2005403181db0015018e301801700360f243ff802721d2005424a84b50ad64aa41f7803500c60c92205c07b07a23c0a1fec7b11d32363c3c7888c86c718b42bb91e522e20b2678182178b6e00e610b82be8037005c00d85770d4a0fda00dc017003600e46c991730d1e0c34085811880bf0e2c2658df1049e13042d98ddf09b100e601c801705924bdc0ed805f0dda0faa164c319002e0b241f5841913be042c0bc42c980360c640bf84b50072005c16480f4863302a4055864885931a943ff856300be0c2c18681d703be040414e8cc906c63c0a14ec0b70c36183c057831880bf1a54349805e81371b9c7d987d70505017e1ed8cc91e05006e02f81db053a017c0ed801b002e002445783eb1ff1017e000801700360e8402f809b05910f3e2db82a2859322bc1f5870905920ed204dc8af0d4a197c95483eb01ea10740bf8311061602a405380ab02021a54347933302420ff202fc05f01350e3618481788137005c00d88af096a0fac1da405f802e006c4578039096a381411e817f06220c2c05180a900be040434a869305e23c0c12d8d2307b5006e00b801b1e06026c0ed86ed0ad50aae66e813f1d25006e03c800f003a028c05680af01621eec73d92cb0aca1b4c32490431bfe006a04dc38d002a009401380170ad61ffc1e7809a8543102c15582a0881719247278d46871b005c2b58569021615d444c8603061a22c4347852f092e3c6c32480a91b5d09fe85f852e82530e2c94d84cb07c6109201cc0390c3a36b40ed84911f3218bc13f4039802e01ec78183cb0ffe005424880010742187401c81290ac6102a04fcf8b16a900e63528619002e01ec781838d061a0c2c1e587ff082e15ac04f841d0cbe000401c8647216e351a20ec0f5047a0ed204fc4910c9202e404f90430a4d105e1e58362871b005c03d8f03002a1a3c1c68ef9025218741e587ff092200041d0840b89060ff61fe84b5096e197c06c870887fb000407a83b51fd608fc11b823d1d0631746b18a20871b0e3400b807b1e060f2c3ff84910232192405c9042871b005c03d8f0307961ffc1fe8562849f093c1c68af716b1066e79f819b1e790ff6347801700f63c0c1e587ff07ae009401386190a5e048405c86110232116a1f7c423265a091a1e0c37d120d0ed61e08417076a3d342088f468783344c4148f4908263d0a1dac41d08163d5a1b1c6bb24cd0c9610c83eb1a263d8c7a88f111d42112481f8cfa854f1e647d98c22839f337479f84151e7906d60da81cf17d10a0e5bb8c23175a4a246104263a53615342654171849205c412242598c5a383483b8620839f0f7c1f18bca836b0f841f18bba835b39140da81419d6604c472141378f324c2c52440e987060dec4a940d78342067c5d3403d8172055c6a34033809a163c6aa81ce80631a4466488048037366c0018ee2802f000400b803102fe3fac053805f24ee036400d80332092075c0ed823d007a1d141f5403d8d9e04dc824809f01d201b42ac929a8067005c018817f01b206b400dc03102fe017c01e904903b600c40bf80a70002017c01e8137209208bc11e81d701b202ac93b8feb0152035c00b86a5013e050482e86c90d1e0c348278033064a006a0cdc4091e7105f6209840d1e6d006e202864903360ed46f8883919da04c400d4141826e14c4074413785de36e46378eaa81d3412404f80e904b218b47d140e986c20fac24c806c813f04dc090406d813e13c420f8e1902623a2201ec03102fe036400b855b0ada33ba018c03101d2005c01e905d00620bbc6dc805b0d4a15848278ef5080601b401882ef000236e437881df002e00f42b0811101ce3aac97b80b906da417482784031dea016c35281571a8e1b1c9488615210a3a6a01ec031007a03a66dc82ef0183016c04b403d80620bbc6dc805b0de2077c97b801700021a9401e8111209e3bd40738eab01763ee41b1806d9d52169474d403d802e15b43528ea900620bbc6dc801700b636e4275855b020a15b41778001007a3a6c07486a507ee4caa01ecdb9194a1bc40eb8c7d05de1a943608e66806300c473d809700620084058800f003a028c2178111002e156c20384eb0ada39ec03d807507de3a6c15384b88063000400b83fd00da05f497b81db19023e04179809708e600c401e8f5d07424b743708e15014e02ec2d680cd0182)) (q (ReplayFast.packedGroup 6 0xbb40eb838706de08c411682f30c561b0c0758dfb016e49f405192ae81d71f1c35282ed06de16dc315801d01d633dc0424387864608bc1188c9306cf1b0c1b1c74b0ace1ff2130c0030c4507463e3800883633c446bd8f251e6603140d8826103a10c967e483f310d20f3a01cc0b7007200a2191ce5900110c660568c5b1992048c93d42f38ab20bca184d30b0bae3bfa075c0eb1c010bce004831914c6324c00082f30611002e6a8810d007231f40fe860300150c462e0878f0f7a0c44362431980120bb418581c50f8e03dc0008c930d521b143db831914ca190a18cc78b00e71704783867d0ed6135c039430980120bb418581c5192600041848b5f1fd21aac4444309861219dc3558a27064d0c263628fe90f6e1e2c184431186b2113a184cb6316be43ac51342f38de2071417986ab1492190a17ec5b30ba50bce36287b70f163fa46f9879921d6292202fc56d09d6017c1ed42c98aee4b2c16442f18c5a038a0cfc1a7033e25b206bc0d705aa069c4b642e594ca1f2a074c0e9149a03a41e042d581ae254a14ecc9918c610846a4427f87fa303a039ca5700e62e22131d2dd1d5606541b441ad97622e041f2911a83370dec3d5417f96e20dc45c6417d86ce4dbc1d3416f856a300209accdd1e72108479f41298e761d02020c16f008205e2090cbc5036a3d22060c0c1024104667dd8d990cd9023e0478f4081bb3a8417e8027079d023e0478cd308363cd2047c427081a3352036c53119fe2fda017c5b9005d017e7938d990b55005e17e80170b6e139201bc03109e900be05b829d00f23b8a00bcea105fa0f5401b40098d4a005c00485711d5200ba026c427085a3cda01ec173011e05e2019ce45026a050c6fa402f805e0bbc6dc801700b6000400485710d4a00cc01e804d2526112c04f81f724ee0adc07984b9193d00f60198017005e36e408086f103be329405b82ef00b6000400492f71e0647bc82e8603023242f41f5803d02fe42dc93b806c807b1bc41f582ef03ae14840ef82471d9200f2019c017005e36e408086f103be329405b8f0305de000400492f723de15c4352838506ce095c019804d2526112c0cd809f0c2e0fac02f86c91a8e1a3416f8fd107b5017e00480170ae200bc1778db9013e016c04b91ef0de20fac0eb810103be1a943638cbb1d36168c0a486d700be04fc2fc405f9d3e3a9c2078ca0809b00bc6dc82ef002e016c8f786030432159c3a58e44806700bc17780171b72040437881df194a02dc781805b00124bdc8f786a520ba180c10c8119217a00ca01ed2f700021a946a382df0156036c21483ee8067132434b87e3216e00cc01e851d0a1216b201ec3eb076a143c36b831880670c8c75d402f80020e840048017005e0c2c18681c501ee0404085803320ba0494026803d1e06028c0bf81f6807b00041d08017005e0c34085800900660c2c949862d07d641740eb92f70b6e13940e280f7009a15c404f81df0202049402f803d074638ec3e0409f82fe42dc677405f847a07da026c4cb07160f8c02f4033802e00242b8803325963c0a019c017005e0c2c18680010216071497b83a10c06086408c8033217a0fac79c81b50ab2027a019c263025100be00b869319923c0c00a80090ae205f40d680170d263324781801505e60bc417280090ae2000418886ed01ee00bc992929301ba1394019804d1f1e33bc0bf404d87d64c9400a83a1009a0e8c71d80ce805f00bc00b41ad802e1a4c6648f03002a00242b8817d002e002482e802f8d263324781801505e2180c017417d8612076c0b7c2f302f203740b9808f811e029c1d1402f82e2002c017817e8233000413f40c186ea0dec5b24009802e1a940048ca505de1bc46dc8f0303ae016c2db817d018218ac31083d107b21dfc29081190d82180433782390b9a05bc0a4411980120bbc00b91ef194a3c0c6dc805b0b6e05f4060862b0c421dfc1e881190a4d030600b800905de36e48f780c105aa0c942c5805b090606b2192c2d50012005c8f78562864704c472443199c8e04c475c42d58182002417786f103ae4bdc000852105aa49dc6d9926c85ab0b54352800905de005c6528f030b6e0a848f786f102fa42f40eb80c10a4236e402d836902d64aa425a832485ab1a9400482ef002e329478185b723de0a842b540c18012005c1778ca51e0616dc6dc86f123de1a9411e86030542158c06042b7817a4542150c4c92331066e1b4836702da0c8a0bec01700120bbc97b91ef000205f40ad819b04ff0c640bf82a08337005c00491ef02fa056c00086a504fe112c0cd427f8e1a0ab48a8419b802e00248f7817d02b612d437883eb063208f465282ef1b72016c3bd84951d3505f600b86a50896002400b82ef25ee1a9400091ef0de236e402d856b255205f40cd864507d609fc93b817f096e0ea213fc0090de2075c1778521002e47bc954856b000236e402d8ca518ba1dec16a8e8316062c4458085851615066e22584cd096a00d4117832482fb005c00482ef23de15ac6dc805b0de2006e11e80968013005c0048f0300f2003c00e801b25961b4c7714121947a0dc452640098012006c7c08063802a009401390bd0c560f3c771844304b64b9405492848013006c85e8008807716cc2e88ef30b81002600b801b0012102c1ea8015004a009c01d405f8996093c29c805e8013) (ReplayFast.packedGroup 6 0x3acc16a83b123ee40da00bc1d1021a041400b80090d7e0bb400d86a5117e00c200bc00919ae0104176800103a2041408683190066009c05a400b80120bb466b8041000218b400586bf03a200bc14181ff070e1a4419181df052a1afc316811101ca0cbc1d28199002e4a62017c2ed18860414086802e801700040048cd7003607440058d0f01ee0d8460987cb20321db4608863914d2066c11e400b808218b40048cd7000204140868319005e00cc0eb800a81bf49143e5405f8aaa3f1a020c6a500be010465282ef0de236e478181d703be040406f80091bc2021206fc05f00821bc40ef81d705de329478186a50012378402f804123de1bc400d82ef25ee36e407b81c50002037c3158f7f0aca42c42c58c09036a0fac7a740df9a1e03ac06f8541180225ac1bd87b10f1e09d206fc09f06f6052c53a409f9a1e12c43d88beb17d212bc5f6404180be006c352804100120bb43e38e590d7e018c083810103ae08c41b780b70d9222fa04dc3eb096a4aa42b581208083017c00d80010082026c0048cd70f8e396407b8107020207140eb8319016e3c0c04f9183079e030468790b10aca0ffc37387b10b16302425887d70f1e3d645f58be917c62f6478385c90f85027e1f584b50ac6139420e409b8082017c00d80010d4a15c4754800919ae0bb43e38e5901ee04040e280850182027a042c6bd0d9208c4969404180be1bb408587ff02ee15d40ed80410619017e04d8db905de4bdc378917703be075c0e28ca500021a947d8805f0012018c1b786bf045e08c42d8861b0b6e187c05b8ea307da04746d18385010a41748b980df096a038414c81a31269038606f84b50dce1ec43eb878f01c2440460683c30b89038618d8bc6810b026c00482ef00be1bc40eb92f71b72077c65286a506de02dc08e85b71d463ec430d80630462092c07b81c50036000404285b712e603846788ea881bf04dc6f9405f81361bc402f8db903ae077c06f819f0011037e6528105100a02dc8d3800880bf026c37882ef25ee36e407b81c5003600040ab805f0036026c17792f70de200046dc80f722ee15b42748bf70b16302406f40e19a1e06d4074821901ea0d8c3d882a714de03843c641579a1e06d4074874b04fe0d8c5f4405f8036017c3528ea90471017e00d809b05de4bdc37880011b7203dc8bb815700361a9404d82ef0de2077c65281d7100a4bdc6dc8105016e3a8c7d881c500023aa410c832507ba13bc656805e864b03a47d98c0e85471acc3588bf880770fe401d428380120bb47ee833081370a0c004809b0d7e0c8c9188062806302dc01842838012000466b83610036303c60885b30bbe0c92123c19f1cb10706176810525a648c4191409f9a1e1b9c3d887d70f1e0a0c1b190cd21d6070204dc09f00120c8c04d819f8d7a0bb47ee92310661026e0e88323038a027c0048cd700020d8400d809b0c5603740048cd703ae0fac176904f1fba159c0cf822f04621c220cfc62b06620cac345871f08ae0a8a04dcd0f04321b9c3d8809b0fae1e3c8668f070505027e0048cd70002006c0e880f72692027c3159183266e055e604858b0ad22fdc06fc0df033e3aca018d34f0d2e07f4018409f83a204340008009020a0c6405b8cd705da006c352832303ae139401886970d7a180c04f8c090b1612d42b48bf71a21027e00486bd0c06086466b810505da00042b6809f0652091c0ab905909390e1e0fe81ff08b50c9634d87b10f1e437c5e141a38d361a7419281a312ad07060e08bce86c71f343d887710f1e171433e85b309b62faa192c94d170e2e842a38b7e85e71294250895485cb2ffc5f58533183508e6301823881eb343c07a8bb284b735346c58004847b2e546be8b8c8473159c10c83eb0e9606d47a840eb81d62eca06fc0e901bd06c65d8834116a106b61be83711285037e06f8a4c8297293c5398a5b1ee229ba07acbad035a2e32075cbad25062ec45c08f711719037e4a98b8105aa037a00dc01b19ae002204bc2311cb101ce0868c5518f900d62ac8c930c85006e01a82f105e600d400d84fb194a0c8c0ef81d700120bb436186a502961b0c1798035003613ec6dc83230012324c1768565216201cc3fe822f01ea0e7c00c8e4480e736e41768231047a03d41cf8096803700d419182f300121b0c00d91af0073018c118822d0592077c0eb87c701d6044200dc0350646077c0eb80090002006c01981050f8d00ce18c8038803700d4191800919260bb4361856705923f7400d8032806b0c8c0ef81d705e618ac0048c9305da1b0c352838700c600d40188073194a36e463e93370b6e15642b480f5073e06a482a809681eb370c1b440978032025a039c38b006b1b0c0048323070e018c3a580351b7203dc35481c519261a6400086c50f6e1ee43c5807305c9018e0ef81d705da000435286bf06de0cc419685b7023a316c40b403585e60c8c0eb83871926192c361820b04721d2c2b38063048e49b401a80a90361018e36182f300120c8c0eb81df064a07442b3874b0c56037435480010d4a08f412d927d02020c6440b80630cbe03d212dcc9304b508e611d823906c5096e1b08fe88363096c0d843878646077c0eb800919260bb43528231045e0e1c018838d194a3a8c2db869706530ca43f1438d870e0e2e0048a63192600041b086ae870f1a9419181df0012))) (q (q (ReplayFast.packedGroup 6 0x257a173c62f05de1f3c12a843885930b241a18fbe8593485c58042b98d860cfc69083471d010ac6000808c854b36e407282ef1f610696783864f0f1102361a9808d01d70d2453d40c785d20b9a046c6a9002a071403ec3e10ab2023200ac0eb0029001e17686bf0d4a001a00ac07d226e031c72c807d034a388c00a914e834b03ac0d2428386b20d6c4de41a580fa1b0c0d28c3684c30d4c55341a58ab21cd20b3c3591bf103ae72c80c780fa031c0754121a3b6102472a40c780fa1b0c004833680fb0d6c0908e59018e01f453b8167002a0b220b3ce5914ee23741bb80151319031e03e80c7024239640b38c930aa6190a0c0c5b30eca1e1c8998f0682cf0d6c1a989988297278428f897e828318ac05c82a504c1048603e8121071504de0e6832681970d4c541407d992601f400486af1a520b1c065891906ee0a0a065c015056101f61a9807d018e00240a5407d9926367410580c7075601f41b9838106fe016409b81410196005449b4141914e1efc3c287b51ef61ef437486a90012082c69387df0fc223dc2bf88bb151a07d40d281811ea904de6ce807d07020dcc09b8937231e457a09bc0c704160eac6ce807d07020164065c8a70f7e1e143de875d0f6e1d343c5827480fb229c3db8d9d00121a6403e8137002a0c6203ec36d114e1efc3c287b51ef61ef437487b70e9a1aa46ce80090416031c1d586990282097416381671aba314440d831b00fa22ec54684a30afe18fc229845501960ae41e2843b0ec21cba0a0c8a70f7e1e143de875d0f6e1d343c58009041609d40a0436d98ca367400483c9073d05be0e6931082d30b1c317916082cf00241e041438d321b143db816f233a0c62063c35306de3964063836d02ce014414c814282cf0d4c0288c9302860ea434c835b07aa25d446e8dc1114d050e978835b0aa2267c29e8990818f0db436180c706a6050a0abd11509f239520a1c36f1cb205dc1b78e591926055c34c87cd0c861c142a28143027a2acc48981691421055e1b78c931cb20ea40ab8d2906a64474561415786de39641d4836d006a349c0ab81670a7a0f421b6c36f18ca324c72c83cf00a20db41e543d586b615144ca43cb8d520f2c97843d186a604da1e7c36f18ca324c72c83c90d5d0f2e1e581670a5638221e5d11d25e1031e16388ab018e31421e4d18f03690ea62ad8eb086df00041d4836f0bda337a1e0cd27261e20721dac00107150e0e508838312250ea6000838b07521c04163862f18a2378c0638478875315640048643073f0d241a98ec487230d241a9855114f90dbe632836f024217cc2f38ebe86df04841b7838a871b083c1454247914e091c3db438b86b63a1a1b7c00924ba156400488a70f6e091c1b6c6a30ada3aa2123c2470c85025651a8094869b00247fe4195832a0d3215fc5b7057d0156262805486c70e0438343618d661be21a8c10307210d3669a9174864b17bc36f43238d661c620a0c14100b10c6e3db87bd0e520c62150c2a115710c6648792f3151d0b261c0837311c1005612a8f7300220054164869322b233f2164c06f0ce21112158c38106e624fa14cc6a305310a9e317825520f50a865728549158d0a663178ec08507357454b427597e209d213fcab707ca2b1213bc6391ded09d62a991b3093e0f842be84510ea210c2123c88f02ad08f61ac8df6847344448814197832e1372116c6ad0d560d3422742058d8647f20ffd1e906a201020efca9b14c1076e3488e2883af45747fa41d19b7620fa0e0c57110d506d64778e79070223ca0d1c4c31abe32e40d141ada04a063c261855b034706ac700810e833f1544978419b941a0dd45474095812a28520bbca13070624520b7c91125e62a420b3c55102af055c1c0837f11f1055e5078383122104de09b890e82830e0c0a0414b8aa62b5a0a0c381142904de1c183811419048600080b4823b14fc7f7410d80f24b2c3698fc2814b0294686410b808227b429f89f881eb4a7c075c35925dd02961588bb305620292072c00926c9027e04f835b135d027e1a3809e81c3002468f40b586b6002475740a58566293204fc349135d025e004820521b6458a042c3e526b5018e032830b03b23a8a020c5570a8a27a2018c0a51175005e2f78fca801706b44a9837716c900263528041001600c4004857725963c0c00b82ef0b6e0a8200bc01700130c8c0048063033e002a031c00b0d9600c201cc5611fc900c6005803100120bb43e38e5902020212018c00903a2018c01c803080c7002c35e81c08073002c0048fe50ac2091a018c00b0d7a158c14180970d99006e2b783f680171a940058ca505de002472c81d703be00c43d9801b02ce02da00dc00b0012329472c81df03ae1a9417780310f661f1c0e28cd70082006c00082f1016e16dc0318c6f023a2244116823106da0da430d839f007212a433940399a1e03a43d8878f04ee304a018c0410d4a00c492780310082002c27d82f12162006c1778fdd0aca162c604814080630104352844b006100ce29c88648063002c004801b19ae39640ef81c50f8e0bbc020800105e2343c07480f718de0db41b4824b070a30fc04f8f8302de4a0a017c2551f61002e00580178012335c16480408017002401780170016335c02080391cb100be00b800b0012335c020801b00021a940f990b11a1e0d842b2858b1812) (ReplayFast.packedGroup 6 0x45c1ee84c71f6601bc49d4041801a00040068e59038a002435480410c6a012a020c00d1cb21f1c02180090d4a010403c801d00ea01ec1308fc300da01f42b98e7480fb3754234406d801a396400486a9038a012e03e82828083003472c81d90f8e010c0208a6302023b54625800d19260bb43528e590f8e010c05b9213038a0024150404783b209c47514041801a00243548e590f8e010c07b82ed192601046378cfd037e1b0c85881ad1fd10106006800902ce39640ec81c50f8e010c6498ea3100a16dc3ab804106224c4445385b306fa1efc5c88ba30f0a047200acd9b1fb2012a006c00d18ca0054023820500da1a141dd8531070a44a411e406d808e00340dd82cd00da044c02a801519264d74044856f08ba30bc61a4089a5e215440a1406d85320052023d113001900560068c65192606ec15782c7040a08f43558015033e1b143de86e90c72448200ac00d03760b1c11e85b318ca0814157801519261b0c2ba863922421e9c3d4878b0f7216fc45383dd00d90056023800d18ca324c00a8089055e0b1c102823d0b6618e489087a70f521e2c3dc85bf114e0f7429881ff1f82067a044c00d18ca324c0448205047a02d40cf82b8816b00346328089040a011c00a823d192615cc05a81a3057102d60ff82b88113011c00a8635050a01547324047801a31940238089058e03aa044c1c5192608140e881e7047a02d429881ff033e1afc261857519720222075c047001a09fc13a863504c207740ea86c30d4603ac40285690d7e395c08182710e9109fe317804719260034632872504fd011e0068c65008e0b1c0dd426180f201d41404047838a324c10287ad047a02d429881ff0d7e067c3518d950986011c4fe423d86b635b20d1c531034506ee1df800c82430f8c4f1400d82420032044c8370611003613085530d86384402a8c93047a16cc7f687b70f162fc461b8635001a319c1f188970b8612cc0e28e68801b1b0c11e82610aa63fb43db878b17e230dc31a87bd0dd216cc3a98e11192615cc164808905ce12cc16581bb038a00342e142e7894a43ac87f865885931b0c11e82610aa63fb43db878b17e230dc44382c9235e12ca164c5531fda1efc3c282c8801b0f74138800c824308f42d9855902421b0c708805519260b2c45a91a5186d04862ac823d0b66324c259912b0f6e1ef43c5879b0dd2048469642bf85da00740568c5b2059050e3548353028506fe35f82ed061607643e3904f1fba06fc7fd8330809f040402742a18d8642c445387b51ef61edc3c586a9050614ac1888f0705ce2f545ef8b89078e2dba020c35b0081015636180550c1108161ad8e0a83cf007c00781e6835b24e429b8b5680ab0154102903918ca0b2c319800919261b0c11e85b30d560a842b784ad063618dc0d682850b5e3fac29882410d8a07b48ff41ad801208f435585b3192607140d68c670a9a0f8c7c286c4854300243618633186e161499b8c66835b002439281ac840b0a840048c93057e0bdc102826118ce0f8c1b582cb047a16cc69887b70f161dac2e181c50376065a1b5c009192612cc44b90f885ef0bc415fc00919261b0c1308c370aa60f8415f422d8fee10da02ad1130ab2015417b800919261a0463383e320720b2c116823d03761b142d981c51f090bde88980090d8630dc00483e10ab2324c15fc7fb0479015602a82a18d86319430140558d86156464986030c660a8402a831b0c6e3df42bd913080ab0a84004823d0b661b0c1168559110e324c2b482610d8a1edc3de87bf0ed61e6c3c282bf00aa319c1f19180857f07b411b85d507f24c6464d84150b3d0156361856900aa100c11e85591ad2162c7ac90fd1e1d0a86004823d0b6615646498015038a0c42138c573057e0f9c220827108d509fe004836b114e1edc1a982a105ee397c15c827e86d700241a991f882af1e5c3eb815685ef2b1c15c8ac484fb01e413e426186b209820fec02305ee07f49694193874e064c46840838c5a3eac3108e0d0106227a1abc62d0e4900360ea81dd001a2252158cd431541032e00085f3019509d6044862d228215dc7bb40eb80aa210a065c08d05620e2c06583bf0d0a3fc4157853119be0d4c07584a106ad032e15885590196229c3db87bd0f7e1e2c3a6875d0f0a0d4c13a80ea86bf1f2c8e0832685630bc404682b107761a141c2853106be4a34898435f811a0ac43428531077e0abc1dd838519be1ccc45343579f1a229a15cc8a70f7a1ba43cd87b70f161aa42d9880d23b618e420485d085630ae435486c50f6e0d4c1584347880e1bfc24988d0868715dc23091b6848f1d1c7cc41d1804e451a050c0a11eed05de0e081d1074502362f9808c816b4d7c698408d811a02d489d808d811a0bc41da8009048e05dc15cc6c3168d05de1a1808d00120ae40bb8642857318b416382551aba408415f8f2f03ba314c1b5843f070a258431242478686023400482b90722091a1a1c00922260e4445387b7036a4bf210ac2151dfd0cfe31c8e72863712b48ab8cea8593129478542b98c6a15bc6ab86d50d121a1c15642b1911e2afa0bbc177070205dc1bf88fc855b09543e786711e5e0e52046c08d00120ab400082c8855b17cc361808d001200540e282b1067e40ac15c835703c218bc17787cf19fa09546dc80e702fa0ab4771431994860d7c47f42e98afa)) (q (ReplayFast.packedGroup 6 0x41740fe90950bb21a6c3ce809b02ce1f2c3c380ed01161c7c37d835081db296452b896714a1026e350801a81170fac0e281cd24c62be2041c139027a446202ccf0701160bf2014c0851fe2021402c8029001a05bc04d808500b200a40b7800d0012020c5ed80ed01fa0b9a076d3570b66050c26984d103aa2b7a041c085005203bc02c816f001a002413a810301060f7495481a2810745b40a88f1f0d7e03b412b83930c5a020c2bb8009243e11b42358c7710dd040e16582a102060b9c34d87cb0e721f343b881a30b7a44920b7d0951fca1004889816e82cf3ecc19385b302cd05be29885d900120eec1c2815d25fa1f5c0b7869b1f664d6c1828fcb1589057697e87d702ba234c0b7c3c32202059a0aec67d0b661bbc56281670561022e182886080b300a400680590115040e48b85db0485022e004876702264aa42b58da502060f8c74c4083a55215ac04140598052002408980ef010a0eac1058fe5239e444c04583eb077e02441dd8385073605bc0ac825b00b2057425a8d9f1b8e165c6e581310a223602045d1cf0c5a0eec1cd83991fca14c484a85d900120efc15782d1119210fc0e181830c5a070c31b821708ca022c00982590b624bf43d3865715ba3f2c15d4217842e0f741f8801304b208de2d888d282bb0674695828882072f8c0d0895c81df00a43f285652162003434d858b18123acc95c87cd0ef203bc5ec81310d661402077c139096103ae07581390e1503ae6c381311b4d00a6075808501e203ac9aa802901d61af404286cb1fca42548c180ef077e0e6c0fe85d900121a6c15782c701224b9411f81290b160564081815d003208dc12fc25f027e04e4635425f9b4e04ec64e4237829a058c1798e8c82bb12d474d4103a13a11f40918d7e81df425407786cb1a320d42014c0eb0d7a021436581fd1fca42548c180090aea10043808d1904be12d40b4871f025205741ab8029047a138c11b843c80531b2c0b485750d7a1a8c9a18109020600a418e831686af277c23e817882d3346484a80ef06a103ae1788085239e0d5c042800d06ce03ac632808505a618ac1c2800d001205a2001c62b017e000c88481c282d31a6c373806d0fae45ec61440eb86be1a6c3e58765001208643018169038a03ac783818918362de402f897086cf0eec042435f80120d6610c806c86af0d5c35185751d520034004821908ba01b20aec57502ba00640b94351a51e47d2120c7011a32473c0bb40838432180c6ec403d8c5a0efc68c8fcf05822324253843f01062342014cd190e023e9c36586bd03fa2014004825f03d210047f290e5048200f497288c9268604a408180b70052110c1a8403d8642427401e42a195be30445ba8a690b661eba138c58b18123d9a01dc1cd007506b63d387d7035908f635e86a10d221a543be408586b2460c042905d00121b2c11e82710a9e005a146c54f050b1294116427185420a3211ec69b06be08f4138834b23162b02138c281170908f691b8b8a810b0d6435e91830d42002414283671faa1b2429885d906de0ddc042823d06da2a8a11ec27106d50216042834b047a006c5be423d81fa14c41f184c1047a34b21bbc5b315ba0d2c07e8b9307c6130431d84d886df14c400b828c86db0bdc1b5c3e31a590a365d7834b15dd0a161ac86bd2306002410583671faa1b242b085d906be1ac4142887f154221f45c58b830c720fe44b3803b05f21e6c3c381cd0b061f6c3d491010caa0a3432b428586962b1c1428abc86cf0d64004918306ce0db41b58b9686db00248c18367050248d45ce42818bbe0a021b5c5df06962b341428ae486cf2e6c1a58ada86bf2e241a58ac4810b1a6c042403b8bbe00ea1acc00d0012470a18dc65316c90c461f0872d17e10bde3c4878b1ef61e9c0d642e795e6176c578423d847a1e42166c2cd143a0dd454e42cd86fe0dcc51e42cb97d62fb45648a5b0b66176c09b4281894a0a02164c4a506450aee09b8a58857307343fc42b1a3ae295a150c5df03bb0f8c0ee429987c638aa142c9670f361e1c3ed87a9035909863c087d704c10a0e2be82f885031a6c13fc639204509c63c4879512cd09862be8d25209508f63b884d8835b18e40d64205a06a34b20ffc6b30afa484459f41dd8d364d6a0eac327060a1bba0ddcdb7056106b67b6910083471a6c3d887cb0f1e1db40d68d2d034506b6579913d17d9068e5f5913d15e1067e76c8edb082a32a20b7c16707861a6c7c4416787c22eda0a1c69b1f664d6c1828af081d71a6c3d8878f1e0e01bc578406d816a01b434d87b10f1e02d478380eb07c2293a05ac69b016a4d6c53940eb839a16ec86f8aba816b1a6c8eb935b15e102268dc8a1b1bda01f6252809c80db0f845e64055a4c21f4a006c06d00021564006805506a6284a02ac06d00aa0e4c1dd806c80ab324c02a864306ea2a4a039c1cd00df1a6c1af406d80da00241ac835b138501b61ac89ce80ab0dfc0b7404b911e2902020c3f91dc100360068001009601e4020800d001201b431a8d591f85012e025800d1cb207640e287c700860bb4352805519260d341b387b30b6217043c787bd0ab2229a025c041001a39640ec87c700861a9402a856d1d460d34025863500e60f9c84282ba8097003402080010d5200241418e5903b21f1c0218805020a298c0e28c93016e001c67c80010a62) (q (ReplayFast.packedGroup 6 0x155402b89870242278c1bd83fc80af15540d385ef094a015c252909b12fd052e1bd8fca828726fc4e583e3112e17bc08fc7590f020a3202fc01b010a040c05b811f14c61af402f835506320bb45228ba5129648142f7805d0d361644193871b0285017e00d811f06aa298c17686bd0d36155402e805f02961e644a881a1167e1b2c5c9414b8bee129415986590f4e1ea43c5871b0b82050e11585b103da4d3a02fc69b149623d402f82a5145d047e531903111b60b6c34d8143023e27dc47489810bde0ad47369047191e3a342108fb2823f298c36588db0aaa40c497e8781023e166c252814c828740c44e289cb0187155488c40b78206021435e801b02863f5436485310bb202dc061814586aa0d3c55240c392f6030c4bd898f137e272407e83e322d23c1a05bc6bd0d92176435086cb016e006c09e8355069e2a8c55583111ad62a7a05bc01b12f61b2c35e86c90bb23f54298813d028a1af436485d91faa14c400d834b016d05164bd898f13822724359857d1e0e0fe43c487930ee61cf428284ff025a0c1a061c69b0696030c4c94143810a040c0a183550286006c45c813d03c6129445c82db069e017450582b31da64c9c6534143803604f44bd8555003622e409e89c325fa48ca09ec13d06aa0d3c553413d93320d2c4e2411f8b3e4c6c2cc4103838a3964042801b1e560d2c1aa86bd0d9225ec0b285d91faa14c405bc69b03fe02dc365899481df0a54071c0e325a2442c96940e3865e0cb40a2801881870f8c1fe40b78d361ec47e5878f0296264a042c0010109020e1f5828b1d9e0a3c6b040058226020c0028c3d04ce36d2042c01b03c63f9484a85d90d4203c4014862b01ba02dc200872507d60efc330866b210237bc1dd80850186033c09f8ca88187083c41340858ac60fac00d8979051634e411b8084816f00a4315909501e21a8405b86cb077e0b143308def0386030c404843f1101030e1cd811f065502de014862b01e2425406e801b03c63f9435e86a10ac60efc16286610cd642046f7823d2666188c75480e303b6139c274858b0122030c05b81af042242ec06780ed0b2e258a076cd85196502de0f180b702c2239a05bc163217502d605a80b6819f39ac10d8c8a816f089469f8ca2816b087c1078221196d025659f89d0810f0fac85d825b071a17d2042c50b0351020e9b9813b189901660d583d280534254303801b801a002400d800f003a00a43a9805910822004087808300ea003c00f8077267607a40b040598012003400d802900ee1d4c8b6887b118a00243a9805901070b1c810405980121d4c42688b70146003c00f933b106a07a402c88d905a6366c2d8847b1f4e04ec627405986e622dc34d808300dd00a600d8029001239bc41291131ae6388a014c029010900de118823504f900a600d807500f200a416380808053006c00491830162028c7f2853100ee02bc03d80790c921894316887300f201ec05880af0c92189431689d50da622dc00e800f003e043c01b83bb0fce0e140ae401b801a002400d8ff12306470a00dc01b001200340148059223e46fc04a831b05ea1f3c67e839d010e0a9a04ac37106e62aba02cc02900360164004809505ea1af47ea856120ba1a8405a932508ba08e4739833f0ade16cc87084fc816b286c6f68e2b06120c9418091f2812b1e8c9928e2280b30164014801b001218bc04a82f50f9e33f412a8385073a41ec04382391ce60cfc05a85db220207143ed882f1ab902d612a862f001241ec043930b1ce5021e2db8153016e225404381f8812b002400d802900b209744a080952292002400d80291282016412e8095016a002454c8aaa816b002400d8029128212942f7863926820f3488b857d075a06ec3658aa2812b006c180837906e621d443b8b5d04162d84044c5db1e0e18e49858eff0f121e2c14b8f7b0f4e445432a86570b024c1a02cc0290036002450d8059070a37b400491b90bb612941e6405980121e8c17a86bd06d20cbc97180890d960a62014c00d003600a40048059222601b68e782cc80b3002404580f1222606d2014d1130036002405a90951fca1764298805901e20c0c04a81b5080212d40cd8029093e0f841c2832300da1b2c68b888f0eb21e0411640b58012003456f800d06fe29a202cc01b07560024105800d062642547f280f10bb214c404a81b50e02346420084b500520e141cc80bf08de01641ae819b0e7e127c1f0874f064601b43658d17111e301c3ac85b50b660fec218406d83be0274568405986fe0dcc5188b69147628e401ec3e1013900a60048fe5212a0eac006816907721b2c11a823b047e345c1f5832b07c614540cf8827019e0c04430401b810a3fc4042802900361c0468c91cf222600f40bb401b810a444c02c800d010a00a400d91cf00121d9c07b806d07ba02d417380f921e501b62b6800909ea0d6434686910d2a18b41c3934e80370024036811300b200a400682190c0630d400d835880db0164006800904320bc403640598052021402c808ba22610041204059810a444c01480851fca158484a85d907560024006869b0116067414492fd0c721ac43e587971fea1d9402c408b9fca14c484a85d91f9641747f28561212a176435080090d36022c157801b02ce1f2c37387870f4e03b40e68ac7240e2b12045cfe50ac203c400481130d7a) (ReplayFast.packedGroup 6 0xbb435287c70202396402186bf03a6132418b40a5838a080c0f281b90bd21afc19882db014a05ba0c0cbb306aa28120b7c6bf0c0a4af479989170612090a0b3c029003617a406b804b0036059c72c81d90f8e010c13d86bf05da1a940df8111820a0c5a06bc029003617a4025802900360034088816702c2006c0148605009639643e382ed001a06040b780d704da3ec20b7c01b0052181402582af02de06543f18727190d060600d804b1cb2076417687c701c61a2c00680290c0a18bc0c080d720d209b431140d781ae3a120c0c01b005218140258e5903c20abc0b78195258a40543f1416f8036012c72c81d905da1f1c07180290c0a00340b7832b1a120aac66883af139905be117832882d31f1c025416782ca07140b0800d005203a434d87b1064e1ba42d98bb1183630948f18a7282cb396402541618002012a0aec69b064e1f2c33e85b30eda2fac17284d6828b090c3778bea8223298c85885650c0a09c2086c62f1c0501ce2f486051dad012e014801b001a01cc4d085f7003600a4708804b18ca04340068029003601cc4d08e1100961a6c50e806d039204440a28f1f0726092c1dc82af1f05051600680290036268450e81c903c6384431581451a3249f441f8c3b0e4e04fc61541458052003400d89a1143a07240f181130ece18246d84111821a15b43518ea9009504360068029003601cc4d085f70052006c708804b18ca00a4039800d15ce006c708810d1592152c0368fca821b01cc02586a3119600a4006891f21a6006c4d08a1d03920c9c2d98af080e7006c01485ff0096006c0148e1118ca0434025834f001a006c0148e1103c604444f280fd131201b403941118052006c0068989039a1a8c2b6814502210436025801b00523844006815d18ca0d3c4fc8989021a27920aec01b00523844025800d18ca0d3c35189f91312057446588ec82bb03e40d0836300fe46bc4ec414b86fe01ca096c4c10d6615f40964111877e01c4738813f196904360e6837f07d103461c091cc809700a4006804b01a200a4006834f02422bc2068c34f15e5012e014801b001a27c2014c04b003600a40a5801d001e007c72c81e50f8e044484a800100f601d403c807725960434803815d01a1052e36580010d7a0afa014c04b001e052c00d81e701464054057807b00f2007c84a8029203602d4333815d8cc218920a5c04b0036203a0a2c3bf0cce1b52025c6bd00963f542b0905d003600a4029815d028a052c632813c8297417400d86bd1faa158436480530bb214c40a583e309aa1dbc3c7884503d62f44533414580361af4025905d1faa1584029814502b9014e17680530f8e038c0ec8e5882bb012c00d802902ba04f435e86c91faa31942ec85310d421fd41f181970ede1e3c406899d115226120aec6bd1faa158400d89da829713041a78aca828b0d3c55f413d828a270c1a5899682073b2c1d88eea80c70f8c31d404b8036040c02587c71cb207640f082ed00c61af4350813d04f6050e0df8101062d04f672c81d90f8e0bb435e80e2825b04b409c81310cca3c12096c4c10b363c243c1812d249904862f886b10c7206043d48657043e0852044c3010111025604a89c8823b1ac431c811d0ff1040e0818063028a006c4cb86bd0d9217647ea8531003604841f18fcb06060c048b285c682430d2c4df41038096319401440638096006c08182ed0f8e018c01382ed0d7a1b2c071411d8302087c90a408586aa0212081c04b0052040c63281448207006c632813d0d7a3f5429886cb01de047419a88cf070a40c4081411d80361b2c35e8c6501de04f47ea8531023a263c4ca898d034e0e2208ec01b0696270a081c9e70db903be35886b313d502de2be86b3209a40da04ac34b133902161a78aaa80bf441c670876e80af0bdc783405385da014c077830f041a4b4c7fd901d065e02e4091405385da39643e381070202080c969404b8206021405b804b00a6015c1aa8b9680a702dc00d805f0d7a3f542b182ed1d8e0bb435e86a11cb21f1c6ee810700a6080c0dc92bd0661017e0428103016e012c02b835500961b2c05b8a63010a040c02b86bd1faa42542ec801b00ba14c434d805f1492253c8e98b9080bf14c404a83e107ba3c1c3c487910ee61e1408e812126324c6c09886b100bd04862988c97024104764a2811d16f904863188573228a118c39383ff053902562e387910ebe1e14219809507f204744a7409592923eca02fc3f90a09015e35e8fd50a6242542ec801b00ae27d42d98f070f121e443ca877100be27741f1920d09b9017e84a89f50bb20bb435e86cb13d21adc1fc85d503da4b4c082820d061d015e35e8fd50a6242542ec801b00ae017c04a90950bb21a8446d837b0f8e493c4bf898501ee35d44be40959f660f8c4ed405f937e27241f181211e0d015e00d8a6311b640c436586bd1faa14c484a85d900363ecc1f083dd0d364bf404a87810c6215cc2cf849b081210848a284630e4e0ffc64a404b816e040c042801b00be015c0258355148a2e945c292050be201742a783e30b8e1e443c9875f0e3a10cc11590cb0b9e2e8a025c35500962e2c2fb855507c6171c090c79122d61f1a025c5f10aaa129402e804b247e0f8c1008b888097290402583e32451015e02f8103010a006c02b89f713ba26044e285ef0a9e052a02bc1430d36))))) (q (q (q (ReplayFast.packedGroup 6 0xac0038041003e425480f801501e2000c1df8d1905ae05da001cd19002a03c406e8039000e044c1f59095000619848408def012205640064003802a00e400387ed022600bc07886bd0d42078c1db83990006062c00281550246076c6bf80670e4e004c61e8e030e3e021c6d4400583c6008c00892b10e3e019c04980b5000a020a020c00b0056078c0038631008e2bb45378bfd13fe182461085ff038e0464020404781360052017c983069e285a015c0070c0e425430381e315da29bc4ff85e91842308c0e382b30c7201cc1238ee6801700bc00a800700164174576905d00ad002e003802f008e002c02b8aec8017001c00586bd23061b24015804b0bb2001c0c38a370dce461c55481ad15d1012e91d8b86808f001c01780150072207a017c015005e41740038c0e805f3fc400a8007005e34a4045806c805f00540178007008e2bb45678ac30116150c3f68864808f00bc00380530096005400390951fca176429880470116002c3f682a300c21ec4374808110ca3a641ef8bbe81032f9413b8bb480c32fec5f3896f183e04bc5e484c121c60fe4381876902621dcc2814053800e00bc00a809b00972ff48c38be8808f29748c38a54805f00540038039181d007e02589fe802b00540238015005e3fc400a801f000e061200ac007002a012c00a800715da005400389ff00a60182032c6b10db9018600a8057800e4552029c015003e001c7f88c22809f0d3c55d404b869e2bb200fc01f0096001c41e404b803e00540038c18808f001c028402f800e44da014c4a50095007e2528015000e007c576855324022ba200fc01508ce001c2aa864b0432129400f837f1eea09fc610401f94da4804537401b8b323b4488a4019800e220a00ac007002a220c00380150052061c00f8a370036002c00c802f008e0d2c2cb8ba90097179413f401980161f343c28187003e00645dc914c8033002c2aa801880371b2c00d40478d3e1b9c3eb834b247100ae567834b171d006e35e81fd000e00540148187003e28dc00d802b005f069c554402b8d3e069c5d48f19171d006e0038015146e1af4350801b04a2101409482f525b1006e003801f0b163934015869f00363112015c4a50b3900a600391831105007e570834b1741006e57483f9159d00661a591191755005600a81e3212a400400acd190032460c84a800701e200541dd83bf10420e64333866b0cc242046f781c3091e27bc01481af0b2e006a006c00d003d00a6067820f0442323200cc2911fca42542ec800701e2394400c855d077e0abc1dd838500161f147bd802918d23032014cc172202305200cd095077e08fc1dd839b000e162c72681490032097a00fc16311d5006e0768d8519850056570834f13e5003610e834f1231002e34e869f1585001e00d8007003e00a400688d50096003c72c81e51046048446c90271b2e316c00a40078096001c72c81c50f8e041c080800b0ae2006c01580010d7e0bb401486a5001a3aa418b81810bd21814264827b00ae074c0d982db20823342003c02b0d7e002c02582ed0036001c76386a5204a0414261818f062d001e176862f037e39640328047000d00ae00d804b009e298c029868b1cb207143e381070202002c2b8816100521a940068ea9030217a43028057005e18bc0ec810d00c21f4407291ab00550186317808119a21c9c030883e81034b9c23a402f8ae21a947548605020e080c16d802e809f00a400d85ff02d20584005804b05da00a4352801b001a013c3178e59038a07840ec80e30d16380c04081f3266e3f7482782a506560e149628141202a0e9405d8445019218847778637014a182466840a5834a280a040c04b1cb2076400d862f1c0607141768029001a0604302805701023f74195838506aa4c2c5d8408183b218bc70181e1020a019c668826d25ce41d2027c16902c2002c02582ed00521a9400d800d1cb23b1c0e2856d1d5206040278057939a015c501404f8d4a15b475482db0c0a010c101802f869a3342005c04b018239640ec81e10f8e002c13d86bf05da1a9400d81430096030472c81d903c21f1c005827b0d7e0bb4352811080170584005804b0f8e03dc014801b001a03a40178a63020500be07489ed021627344fc869b01de07fa005c04b018239640ec81e1038a1f1c07b80a502c20bb4014801b001a038c345802f0aca42c4081800b009e059406b82710fa233f4072866102d6020206bc14502fe0d5460385b31761013e3528577009e332c138400b80961f1c07b8e5905da07840e28c6f19fa0034014800b02b900be00d804b01820bb43e3816100520034531802f01ad03be4e6837d11d9035e00580ef01ad05961aa8b8081df1a6c07740c18182006c01485fe81d317840b340c18052012c0b0800d0182298c72c87c701ee07145cf81448183058405280c102ca012c176801b01d23b1a0b3c355176103a60e28029001a03a402582ed064e16c46214145864e19f42d98144818300a402586a5003600340b38a631cb21f1c0e2804301ee079406081b70c5605b436a40c181820572081c9f9139a279408189ec82cf00a400d800d0d3603a407780e920621a6c4fc810b167e27b2077c355174e2e5416a853f167d035e81889f9139a03bc08589ed071226ea052c16100960bb401486a50036003406b816714c639643e38043014a) (ReplayFast.packedGroup 6 0x1a3c2d18571191200b403b801b014e036c06c88a51a8e02d40738107061600841d1401b800615c400580110072008c3648c89005a4b7403b855f08e2007c202868f017e03340a8804302f242dc02382df1a8e006a023c039000619a42f18d471a6e3344833808e80873fac0b5845f061a12e433480b4805b05d414380d50115007e3508571074e0e8493b81510daa021c0794011801615c41dd83bf0d0a210414f801111a2066405f8f3101a605e478990710002143403087c0802300441dd83bf053e2104005800301b60e5405f899b1c3606444b284b880230eec1df829f1082002c2b887012226232470e88a3033206444688175038242dc22f8c270da9002e00180b1017a02ac05d801f090a122c24484a70956121c02183bb0d0a002c88981c125ba05dc0a9836500221b2401686910c5100b6253852f0ace1c940528f9302120a4a008c043077602ac05e80b10176007c253800b22260704245817706ca121434586288017010c00180bb003e0efc05e80b100020e2c3428531055e12ac253849b005a002c04880110bd20f8432c87a90eb610dc02e89f0805b010c00183bb003e00b4255855f22ea006e00d87e2808700b400f84ab017a02ec05580030072157c15b81270d921a3c02382e1040e334405a929306160c340218057004300840be40578006419c0fb4047803e15c401c800308e21a8401684ab017602ac05e80091a8e0b7c050874302e20914137827900ae20fa016c0ab0159007e05580bd0ae2000c023809f0d920eec347801f02fa1d0c016808300d2093493640838106011c2af87c11e462342041c003008e1b2404f83bb017a1a3c00f817d005a15c43a184710156024c93680b50616404c010c2732189007e023809f0776000c2af80ab017a020c0568d371a8e3344833801f24de008205ac0031a6e351c94b40838ae2020c2d54093815602f42f183f505bd020e023809f07761b3c29880bb0006157c09384710ae2124c04980090082020a049c0bb015602f405882d9100e0b82023c0930073011c01c4093815649fc46884930b0e159c35187250fea024c88980a50f8202b67f587c9028d02962b884eb09c2051c0b9834313bd024e1df927f012601a413c87c109d6051a04fc57100061a842af86cf08e20adc36a88d100023c8c04f80419fd6010204fc00100da1f02011c6a10006008c04f83a11336028e1df927d01e63c7204fc0230d921a3c2af809f072e327a04fc5710006064c05c809e804715c4364868f0abe008c1b48151013f164c2d540238abe000c011855f08e21b3c2988405013e020a00fc1cf003e3cec20d8cd881070eec00188d11afe07dc2bd80f7049e37c426584c101063a5c3e0409f88e215c47f588ad208200240204075801201d204cc9310c7224ba04ac00324862c8c051809f170a02645298c65012a2f7204fc9dd0012491a04cc003164602641bf8ac10012029204cc09f15821a7c0568be117be02645ee40afa2020ef432b40ad80062c8c0568009158202bc19e8be2815f056c056c0a500062c8a052c34513b9027e04f80011709028e00083391581027e0018341164502565ef8be1013e0254529409f8d3608044ee800915820dfc04cc1cd01bd02565ef85db012a04744ee40958c721a6c35880090dd60b1c56083850ff23fd40e283731aba2db2049c3bf07760a7c16e409196a60d14502408b88be033473f408784261d0a042c8e501f2264a041c5351015020604080030361016e1778db90de2403c02d87e281030004578800306762d4203dc001000626bc1a089c680f31a7c21a40758006027a018c4a503ea00c43d4813f0eb610da039c6fd0276301a036c32124ea0faa023c009008d019e1a2833b1329018627592aa80b319ec02c8c730b96321202cc42d084e38b2012c01524de100c6cc8025024a215202bc1fb037a05f202ac5ef0bca2ba2029c2e715d9014631c86b51ef61e54880831505f900fe3158255059e18f4643870f21ba074401f81b905f6089c33882ad0889013e6588edd08561044655404d8a864992025c9b506762682023c00301e901060bc817501ce4c8201cc003066d00de1029114806b130429a920a805f14cc2be84c10f863ef43eb87dd0ed61e140958d7c805707340e48a8b001226d2011d00311a1008609a804d19b2107c669401f885a104c66a401b803617f411985f7183d006e1198229140100664d2811b13810056202840301564e32007c0590805001e1c082e88007000c0038015001e221200ac34b06aa211c0048814801f000400380030162028c03d807500420074007884706a60d3c46688152306005482e86cb0976227408a83f108ca03f42268892802b000c00780a3000e0d4c466834f102a3e9c84a80b1015e02b46c680152246332200ac07500f200dc1188235113620ca001c0030012001c000922113dd002e02789d88007002c00388830016000c003801101324252009cd0519ce10542108f448023014400f400b8016001c5cc400d8afa129400d400ba226000e0018007226e001c0018051002a002c12080030016005464980071a52190c00883a90aa20032008c0070a8a31c2005c003002a324c0058685077e0eec68c853105820e142538054801b0d4c561400b800e34a401a4005810a0252001c00b002a001c001905d003d000e00580190016)) (q (ReplayFast.packedGroup 6 0x177c5704023800a003c0058341154e2b8c57286390d921aec566811b00060fe42f2890b1c723eec724400f8012002c0028341068a00044e2400b800a000c59b80030082002c34d800f004e008c29f86b30afa04b4581802b01c2248c69091cc8057000c510853f0d3629e47b281cd25fa3f8c3688775026204e439e91970a01009e01580410016003c001834b06aa009c7b292fd008e29fc29f8260808f000c1a5835500560104005869b001e069c013898b1eca011c02591890a624462023c0030d9e45cc29886bb03fe29fa013c69b000600244bb837b0d9e14c436481ff0d76009a005c00300162c2c004835500f5003e01580050006011c011834b06aa003c013404b9366002454440238082008c0154047808200ac002800309ee14fc2be80470d9e18cc36491790d1e012c97e812d26d62c0c2ba84e90b16248413180ea8097011c29f863322f215f435981a70dba01261d692fc808f0974020869b0006012c023834b109e21445878b0d01123c62023c04b009200242be853f0d36000c53c8a89008e2a1a025c00306aa2c3c0908b0c809315f429f869b000626944d889b3008f069c03283ad1e310106000802b008e1a6c36486bb0006012c5438b31069e01042be89b1164e0124514837f016d012e01580470d921aec001804b14fe0d3c02985b30d36000c2ef8029064e2ccc0e68c651445014e001885910ba0eac1bf808914463194599404b8afa00ac023869b0d9e14c400180530bbe0fe41888283009631940f180571316269c06891cb11bd015e00185fb0b423b92029c57d0056011c34d86cf0a621b2435d80030bbe0fe4188828300960aa400a85a11ebd012e5448b1d01a2100449840498d9e14c436486a7000631943758d89070a010c199404780062ce2015c003007200ac0658075008d00ae02480110416000c54580810d622d3434d887110da00e41d5802b145a31941638b530c7202240eb402b800601245458b4d010216cc015837f0bbe0c9a024c003169a02042d98039001226d409085e116a63194516802b064e0dd402d8afe808f000c065925c8087127c02440418a9615f435990e300821dac0988fcc80834874871402794fe00244d44023800a000c582800f8e2a443a005c003150a0d2c58540058016003c002855f0006450c2af8ade800b003c002401180060e2c97080030716012a007c00b0abe000401c400586920d4c0028003011a2a12005c0050006008c02180090016023492d400b808600240118005001601040018a8b01f2003c089800316562cd4040856707f2009c6e7400f800a002c02080430012000c0118a8b01f22cd4040856d001e0fe40088dd10bbe2d32008c00b0102008c001804300224c5402382a916a617943f140478086004438087c88087008c005800300860e2c96f89b48087000400840238016004419d8349068a008c00089a080470cec1a4800b00122b5408d8081000a010400880030a860fe4021856d001e011c011813b00a606248f88e39063e33d2029c0090006319416982a9187222d47f5831f157601fc69d4047800a000c004808115aa0fe4021856d001e4c548c88e38804702040048ad507f2000c0118dd10552014a021c5670ece044c0128dce8083010419d8349068a247c00488ec8083000c499835306b6242400488de80170044002800308e20004089800b008224bc494892712120fe407e80271ba2177c49640418016001423880110002044c3678531000600640208ff100860e040238b33163e005c597404780060044000800508e2044c00580190d9e01047f88043070214c40238b4f164e005c5a4404780060044000800508e2044c005801900823fc41fc80271ba2179459e4027800649bc00a8d99080a100c7dd80bd0176009c093820902f6016409988bd083e3182021ca8714fe2a241fc85e50c7237447dd8dda8083000c23880110002002c00c8005022601045438a7f131617ac1fc805d1ba20054636404180060d3c4d5402d800625dc1a78a06803303ec07c8a7c80170cec00284710022000408986c90d4e1b3c298800b00322b444898abd01f61a740168ad30bca18e46ed80411f76444c26e8dd10706102481140418ed21db47bd86db0b220e143758a10805b0004002891308e2044c00182d318ca0aa445a8a111fd634545594023802a0c7c6c1401988e20044000833b157e0cec0088001003200861fc8ada8033130408d80050022000436785310d921a9c19d85030eea1dac3f5891480170d1419d88dd133a019c00589928023001400180390d9e11c436485310d4e0044004802106820d1447189c1139226fc00c87eb07f2130433140218022002400189ab06aa2c1a008c0110006006c1a58a808037000c583401186760d044868aa115462aac005c4c10fd6046c1fc8662800b004401c801b01520014389855f000602e4093800b080a008c3f1801f00124a4c04b8021005a0d544d885e50b9a196c4d9402d934a17ac586402186820d144e485e50b9a196c4e5401f803e000c54083411549007e001833b06962c1a002c0110072157c001801b0172049c05486c90d1e0c2c00f9295000a01a42f587e2803f004401c86c90d1e0c2c2388571003e0104124401f802200e4364801b0152002c345802305360b0c7cc8f6b0971006e001800b002200e436780230d92) (ReplayFast.packedGroup 6 0x3f940378685022601f4915406f805e013c0038e771fca01ba03ecdc907c64902037c2ff029a162c6eb91390676100c0438f5880d72ccc29c8b28809f0d3c02786cf000e3f9419d8036809f1b3c3008fe5069e0cec4d740378c021764632814b12ed008e367804f006e39dc9378fe50c02006463282ff0046019c597402385fe0fe419d81e30046150c76f404f806e00bc7f2922a806f0f740178019000e1b3c2ec8fd50d4e39dc7f283ab0b660cec01b806b14560dfc22381cd115211ec3cb87930e7a0c1c175804f0bb222a43c9872b039a0dfc59985b30416021c01d85d50c8207c4388903d205e1cc4129826b04d2031415e406ba22600bc01b804f869e016201bcc65077e3f9473b86cf06761804035926f05fe078c011866b009d00be19d802f07ba0064037807d006e02742bd849b0b4e34cc2b783ea80fb3f9459c406f805e0f7400c86cf0bb239dc7f2803e80c324a4006892a807f18e40198d2d0f121e2c7bd87a7015d00ce597800d168100be0178fe51faa001c19d8019001a00fc01940459fea1b9c41840338d1a2d043428117125a2c941c08032807f006431c833b0c963f5435386cf1fca01dc01d8607070a1bac512402f8676192c00c86cf1cee3f943038b2f00ee0e14375801d8572288a00cc6cf0bb2001c00c803f1b26018400e911314e1007673b8019003a00fc7f28c050d3e0114252807f005d01163678d931faa00642ec86a70d1639dc1b980450dd60e14252848d0c6e01bc3e88b7280df14ec16440618296302a01fc019000e1b3c7f2803f0bb2052c5a4833913f500fe00e80190d3e39dc7f2806113ea27ac4d8803f06e60d8201fc0611faa261440c801905fe1a2c347803f1371018600c82ff000e1b3c2ec8fd50d161a3c7f2806110ce2d2451481cb00de00fc57d406f86e601ba030c339003100fe01f86710fa21c343e74045803a006473b838106fe240c5388a5f080214ec2be84a5096a162c7b0401d9faa1a3403e86e500320bfc3428117008a043c00e856d00c101c6367860100e20efa03ec0191fca01f419d8b2680fb006473b8fe50d0a01f419d892e80fb1a7c1c087cd0ee2438c017c33b1661009e48d80b68033000456d40079faa1a3c07b830d000e00bc56d40078d9e001c3008026800f39dc03e8019000e3f5434780f7061a1b3c346808b0dca13cc1ee833b010901ae03583be81172af45eb860717a601dc1c286eb05722942042cad3159e346c01b407d803203dc0138d93005e3f54347830d0d1a39dc1fc807d0dca13cc56b858b1a3649bc29d8f5880fb0fe45638ac30c7200342d982f9008e438456b857b09362ac402fc56f0b4d00be19d8006804f00647ea868f01ee0c34013815f00be00bc042405f81ee0232013c027000e3f5434780f7061a00bc19d88dc805f0d1400340278032001c7ea868f01ee0c343468fdb06760d144c94019800e006407e8027068a1a147ea868f01ee0c3407d88dc804f03f401380190d0a3f5434780f7061a364c07d891d064a2462013c0fd00321a147ea868f01ee0c3473b80fb1225006626780071faa1a3c07b830d0d1639dc7f2801901fa2b5c013899503de00bc95391ed0c56017c9898cc480bf162c787402f803203f47ea868f01ee0c3456b906f004f39dc6c98ad3159e0f8c03e401981fa13040038fd50d1e03dc1868ad70a6615f435c87770f06466a003ce771fca006402f808f0122001c07f89291262009c017892a804f00647f2809100be001c07f89311cee24a404c808f1faa1a3c07b830d01161a9c0138925044600ec47840078122001c02f8fe501f2249a048c08f000e006473b8fe50d0a024458f8b29001a0252048c0fd00bd023e003805f1fca03f459340079fca2cec7ea868d01ee3f946b786e51fb6017c00c86a70d9e39dc59b8b3d0bb2001c0068b14800f18e434f84a304fe001c25e405f80323f5434780f7061a1b3c2ec86a70d1a39dc7f28a87151218e402f86e51ade2b5c53d8d1b1e2d017e7f28fd50d1e03dc1868019151229f47f28fd50d1e0c345438e7714fe0c9454240199faa1a3c07b830d0d4e1b3c73b8fe50c02006453f8a8713162a141fc808f00be29f2047c6cf0c0202367ea868d1cee3f9404640198d9e180407b8fd50d1a39dc7f28019011b35bc279909d20d60b8a00ccfe501fa02348e58018811b3f9407e8b25164e39dc58f8b1300ea025434280198032249a02fc53507c6017a017c639005d00667ea868f01ee0c347f2801881172a1407f892c81130e0c1bf838111f5021e5a783f91665020e67d83e107be2c9202dc13b00b501fe29d8fe6801b14ec006407b8b6604da03bc5ef00ae440203ac5df062101a600191e080cb000c8f340618e460efa02ec5e51ed1016e2f786f680b301644e5834100b5016602c805b800626ca02cc33b0002267a02bc5b30c721f5c3ec87db0f161e1c8d44017802e0252029c3dd0081011e2f7863912ce482432a40418bde215a015d107225e2fc2013c3e50b66176c69680b30f16055a011c5fb131625dc0e689ae80231acc2609248801f00e400780010021003e0118603001d008e7f88038802b4c540a7400f8012002c19d834915bd00160058005001e0cec1a4834515ce00244fc400f80160cec007800500160d045538003068a266401182a90d921aec566811b15c60c7c00a83f91c72))) (q (q (ReplayFast.packedGroup 5 0x1a7c00180330c02006c5a280171681006e0148b3c802300e40078011003600ce02f80031355006e350800b0006180400d8023089624b449589310132018488b86cb124d008e0098531001618042ec800300461b2c01d8033169500ee001803b007e2c5c59683e1008100fe001803b008600fc0238b14807f000c1f0803e80772d1459980751639008e00585d90006008c5a28b4b16522c742d980728047002c2ec800300462d045928b190c720f7c01840238d3e002c2ec86b10c721fe4180804480370d2c00d4011801e1a8401c834b0016000c82e80230c0200444918b0f16162c142258543160200b61f08bf11dd20172008c00b001e008c300905d002200e400180130ac200b4496893112520c94493402d801e00e40098561001641743508003077e0eec420927d058208fc1cb917500da35fc69c9139068e3a6c25380828047003c350800b00be000c0114011801e1a8401c800b00be000c0168011004704f446f83bf0ae21b5433386068023002c300905d0d420d2c34f85d9000601342d9803b161e008c0638b330ac22ca407e83e3002101360018b0b125a028c1dd403b8c721ac482e800300ee015c1c286d9031a0eec57a884f10a22c141c789670076011c9838a6a805b000c59b800b001e00b430080390696000c0268af5161e2c2c1b98280809b002c30085d90006444c50f869f000600a4025ca2b009a2d2a00ec003001a0074019402d8072002c2ec805f000604f402589af009a3194016404b807204f402f86b10006268c1b9869f0016176402c80498c72011201cc05f0006262c00585d90072017c001898b0016003c300804b150e2a148268076807300e453c860100962a1c5428077009206b202fc34500060d3c540404f8676265a026c37f00f500be3658ab0800f3f9473b86cf0026013c3008001000e29fc1a28994800f1b3c02780010c02004c00c80071cee3f94026802f13150136367804f000218047f28c6500e2078c1a285fb0099013e00080131fca013c542802300263f9402780190c7239dc53f85b300ce2b5c1fc804721c20be424d8a7b0af6017a033c0131fca006473b800d14fd013e7f28e77000e0064011804f00ce00bc00c86390b661a6c00986cf0bb23f543538e770d4201dc870838515661bac22580890089019e0098019000e39dc7f2802f159d013e01780668047000401180130032001c73b8fe5151200be08d83f90a86009471a93151b9d008e0098e7700022b4a009c04f004600bc17f8fd50d1a1b3c73b806b022e13cc24090730de612d40a6858b0356100c009406b805e013c73b8fe500de0cec035406f805e013c01182ff000e) (ReplayFast.packedGroup 4 0x2b5c82e834115562b445778ae90a8600642b08ac520ba2b44889809b14322adc250919d006a3f4c3d382648017003402f80031362002c008800d000617643008b4f1692005c5a1801b164e00e41a58013003214c400e83e126aa2c6a00ec00b0bb200743ac875b0f16171c18086e2803b129400585d900060a1421b878102761e2c22380790b8e28a457d81c5261d006e44b83e3023d005e006801100720d2c009801900161764001905d0ac22c9c00b8b3116923f4c0e691131451005e02f800d002200e41a580130006002c00c8561164e03f482e869f0bb226a46be89af0eda3f4c18087ca8027000c5864011801a00e41a98080801b00e4007800d0022017c00189ab0696006c0098531002e41741c080f90016000c300801d165e2194592401d8016176400185b3003a2ccc59480630fd500761c08003003a077458f401d87021a7c35b80488037005c82e800b000601945828b030c022c3c1928b0a802f417400580030ac215b40038fd500ca2c14346860109de2c3c0298b0a801b00e40088381001e0d2c34f800b0006003403280690c0206840618b0e801b00e400880f9001e002c02f8003002e1b2c00d89ad1352003402c8037135d006e365800b0bb2000c30080231b122cdc001801d0095005e007800b0072004c29880110702)) (q (ReplayFast.packedGroup 3 0x1c29880050b2a129425a801b0022004c3658015805e2b141f086390061004e568803d15650046005833b000a000c27b811b002a00440108e3280233c8c8f68e3e801b017c027800a800b002c19d805f132e0014005833b001e2b5c82e8341000618040068011155a2aa4551854307f2046c00983251541004e2b08a09004a38d2008c01100160cec007809b15ad0046005833b001e2b5c0038561000a003430085d920ba00445758acf15862fcc55a401180160cec0078ad70ac214c400680050c0241742d9801100262af4559805b1ee1004e192802d156100465638ad300562ae2006c00500160cec00786010bb2) (q (ReplayFast.packedGroup 2 0x2aa42f784a5002a2aaa003c00b06762b74005833b15b2004c008800500160cec007800d094a006c00b86cb0d36001c29886b5002a2b442be802707660cca00bcac5002b18e4028920e80230044009c00b06760152008c00b0676003c20080070a6200142ca80110aea158c00d80148023002c19d800f0802) (ReplayFast.packedGroup 1 0x1400080030012001c4e183411355001e003800306aa0d14583400780020016002800d1fe2007a002c00500160cec1a08007155a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29864 : (runProg 6 (evenMask 217) (s29864,get4 s29864 0) p29864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h45 h46 h54 h63 h64 h76 h80 h94 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,(R Z5184 u115 115),Z964,Z964⟩,⟨(R (R Z1814 u100 100) u115 115),Z5814,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2710,Z7220,Z2710,Z2710⟩⟩,⟨⟨Z268,(R (R Z4438 u45 45) u109 109),Z268,Z268⟩,⟨(R Z1126 u94 94),(R (R Z5319 u45 45) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z6761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z7439 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z472,(R Z4931 u114 114),Z472,Z472⟩,⟨(R u28 Z1299 28),Z5432,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2212,Z6873,Z2212,Z2212⟩,⟨Z3449,Z7613,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),Z5066,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1519 62),Z5606,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2411 63),Z7045,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4182,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z984 28),Z5209,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1831 36),(R (R Z5855 u114 114) u115 115),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7261,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4578,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5342,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2042 36),(R Z6792 u80 80),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7468 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4952,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,(R (R Z5465 u45 45) u109 109),Z1381,Z1381⟩,⟨Z2234,Z6893,Z2234,Z2234⟩,⟨Z3519,Z7676,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z771 12),Z5086,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1601 u127 127),(R Z5632 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2481,(R Z7075 u80 80),Z2481,Z2481⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4276,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1017 u92 92),Z5237,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u117 Z1903 117),(R Z6345 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u63 Z2843 63),Z7285,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z334,(R Z4650 u114 114),Z334,Z334⟩,⟨Z1213,Z5375,Z1213,Z1213⟩,⟨(R u57 Z2086 57),Z6813,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u115 115) u127 127),Z7495,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u12 Z564 12),Z4976,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5488 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u36 Z2250 36),Z6913,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3585,Z7798,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z854 65),Z5118,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R (R (R Z5726 u45 45) u109 109) u114 114),Z1659,Z1659⟩,⟨(R Z2582 u54 54),Z7124,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3866⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4342,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1079,Z5282,Z1079,Z1079⟩,⟨Z1969,Z6740,Z1969,Z1969⟩,⟨Z2911,Z7347,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z392 1),Z4907,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1233,(R Z5397 u114 114),Z1233,Z1233⟩,⟨Z2164,Z6857,Z2164,Z2164⟩,⟨Z3321,Z7550,Z3321,Z3321⟩⟩,⟨⟨Z653,Z5022,Z653,Z653⟩,⟨Z1461,(R Z5516 u115 115),Z1461,Z1461⟩,⟨Z2280,Z6951,Z2280,Z2280⟩,⟨Z3663,Z7843,Z3663,Z3663⟩⟩,⟨⟨Z907,(R Z5152 u115 115),Z907,Z907⟩,⟨(R u36 Z1724 36),Z5771,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2670,Z7182,Z2670,Z2670⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4146,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u115 115),Z5194,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u36 Z1819 36),(R (R Z5821 u45 45) u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z7225,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z293,Z4464,Z293,Z293⟩,⟨(R u7 Z1132 7),Z5324,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z6773,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z7453 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,Z4937,Z484,Z484⟩,⟨Z1322,Z5436,Z1322,Z1322⟩,⟨Z2217,Z6878,Z2217,Z2217⟩,⟨Z3472,Z7621,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z5071,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1557 63),(R Z5612 u115 115),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2434,Z7054,Z2434,Z2434⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4200,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z990 28),(R Z5217 u115 115),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1835 36),(R Z5970 u80 80),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7265,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4594,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5346 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z6798,Z2059,Z2059⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7474 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z545,Z4957,Z545,Z545⟩,⟨Z1387,Z5470,Z1387,Z1387⟩,⟨Z2238,Z6897,Z2238,Z2238⟩,⟨Z3531,Z7701,Z3531,Z3531⟩⟩,⟨⟨Z782,Z5093,Z782,Z782⟩,⟨(R Z1605 u127 127),(R (R Z5638 u114 114) u115 115),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7083,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4294 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5242 u115 115),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1925,Z6715,Z1925,Z1925⟩,⟨(R (R Z2876 u115 115) u127 127),Z7292,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4682 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1220,Z5380,Z1220,Z1220⟩,⟨(R u121 Z2123 121),Z6818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7504,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z621 u45 45),Z4982,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R Z5494 u114 114) u115 115),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2254,Z6920,Z2254,Z2254⟩,⟨Z3611,Z7808,Z3611,Z3611⟩⟩,⟨⟨Z877,(R Z5122 u115 115),Z877,Z877⟩,⟨(R u65 Z1689 65),(R Z5740 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7148,Z2619,Z2619⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4358,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1098 u54 54),(R (R Z5290 u45 45) u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1974,Z6744,Z1974,Z1974⟩,⟨Z2920,Z7392,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z421 65),Z4914,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5403 u114 114) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,Z6861,Z2175,Z2175⟩,⟨Z3335,Z7572,Z3335,Z3335⟩⟩,⟨⟨(R Z678 u46 46),(R Z5037 u115 115),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5539,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6978,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3707⟩,⟨⟨(R Z915 u114 114),Z5158,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1756,(R Z5777 u114 114),Z1756,Z1756⟩,⟨Z2675,(R Z7194 u80 80),Z2675,Z2675⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4162,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z5199,Z973,Z973⟩,⟨(R u36 Z1823 36),(R (R (R Z5830 u45 45) u109 109) u115 115),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u117 Z2748 117),Z7235,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z297,(R Z4530 u114 114),Z297,Z297⟩,⟨(R u7 Z1141 7),Z5330,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z6784 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z7457 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4942,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5441,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2222,Z6884,Z2222,Z2222⟩,⟨Z3500,Z7628,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),Z5077,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,(R Z5620 u115 115),Z1574,Z1574⟩,⟨(R Z2452 u127 127),Z7060,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4224 u45 45) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,Z5224,Z1000,Z1000⟩,⟨(R u36 Z1839 36),Z6030,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2812 126),Z7270,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4614,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z5363,Z1193,Z1193⟩,⟨Z2072,Z6802,Z2072,Z2072⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7482 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4963,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R Z1391 u92 92),(R Z5476 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2242,Z6901,Z2242,Z2242⟩,⟨Z3547,Z7721,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z5097 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1612 28),(R Z5645 u115 115),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2507,Z7093,Z2507,Z2507⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1047 u53 53),Z5268,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6720,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R Z7298 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),(R Z4700 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1225,(R Z5385 u115 115),Z1225,Z1225⟩,⟨Z2145,Z6837,Z2145,Z2145⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7516,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z628,Z4988,Z628,Z628⟩,⟨(R u28 Z1409 28),(R Z5501 u115 115),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2258 12),Z6926,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3644,Z7813,Z3644,Z3644⟩⟩,⟨⟨Z885,Z5139,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5754,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z7156,Z2634,Z2634⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4363,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5304 u115 115),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z6749 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2928 u128 128),(R Z7409 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4922,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5410 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,Z6865,Z2185,Z2185⟩,⟨Z3384,Z7598,Z3384,Z3384⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5049 u115 115),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u62 Z1504 62),Z5549,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),Z7016,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨Z938,(R (R Z5170 u45 45) u109 109),Z938,Z938⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5791 u45 45) u109 109) u115 115),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2679,(R Z7198 u80 80),Z2679,Z2679⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4172 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R Z5203 u115 115),Z977,Z977⟩,⟨(R u36 Z1827 36),(R Z5841 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u117 Z2757 117),Z7257,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4562,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5335 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z6788 u80 80),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7462 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4946 u114 114),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u28 Z1349 28),(R Z5458 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,Z6888,Z2226,Z2226⟩,⟨Z3506,Z7667,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),Z5081,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,(R (R (R Z5626 u45 45) u109 109) u114 114),Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7069 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4260,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R Z5230 u115 115),Z1008,Z1008⟩,⟨(R (R Z1895 u45 45) u53 53),Z6213,(R (R Z1895 u45 45) u53 53),(R (R Z1895 u45 45) u53 53)⟩,⟨(R u63 Z2830 63),Z7276,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4631 u45 45) u109 109) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,Z5370,Z1203,Z1203⟩,⟨(R Z2079 u100 100),Z6809,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3034 57),(R Z7486 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4969,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1396 28),(R (R (R Z5482 u45 45) u109 109) u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u12 Z2246 12),Z6909,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3566,Z7774,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R Z5110 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5714,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7112,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4333,Z141,Z141⟩,⟨(R u117 Z1067 117),Z5274,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1953,Z6731,Z1953,Z1953⟩,⟨(R (R Z2904 u54 54) u64 64),Z7314,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4724,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1229,(R (R (R Z5391 u45 45) u109 109) u114 114),Z1229,Z1229⟩,⟨Z2160,Z6851,Z2160,Z2160⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7539,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u109 109),(R Z5016 u115 115),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5512,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),(R Z6937 u80 80),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3653,Z7827,Z3653,Z3653⟩⟩,⟨⟨Z895,Z5146,Z895,Z895⟩,⟨(R u65 Z1704 65),Z5759,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2666,Z7168,Z2666,Z2666⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u45 45) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5314,Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z7421 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4927,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1277 121),(R Z5425 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6869,Z2194,Z2194⟩,⟨Z3390,Z7603,Z3390,Z3390⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5059,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u62 Z1513 62),(R Z5579 u115 115),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2396 u109 109),Z7031,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3722⟩,⟨⟨Z943,Z5176,Z943,Z943⟩,⟨(R u36 Z1773 36),(R (R Z5802 u114 114) u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2683 36),Z7203,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4102 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4126,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u115 115),(R Z5185 u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R (R Z5817 u45 45) u109 109) u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z7221,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z288,Z4441,Z288,Z288⟩,⟨(R Z1127 u94 94),Z5320,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z6762,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7440 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z473,(R Z4932 u115 115),Z473,Z473⟩,⟨(R u28 Z1300 28),Z5433,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2213,Z6874,Z2213,Z2213⟩,⟨Z3454,Z7615,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),(R Z5067 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1520 62),Z5608,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2420 63),Z7046,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4184,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z985 28),Z5213,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1832 36),(R Z5860 u114 114),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7262,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4582,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5343,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,Z6793,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7469 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4953,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨Z2235,Z6894,Z2235,Z2235⟩,⟨Z3521,Z7677,Z3521,Z3521⟩⟩,⟨⟨Z774,Z5088,Z774,Z774⟩,⟨(R Z1602 u127 127),(R Z5633 u115 115),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2485,(R Z7076 u80 80),Z2485,Z2485⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4278,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1018 u92 92),Z5238,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u117 Z1909 117),Z6429,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2848 u53 53),Z7287,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4654 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1215,(R Z5376 u114 114),Z1215,Z1215⟩,⟨(R u121 Z2112 121),Z6815,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z7496,Z3071,Z3071⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4977,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1401 28),(R Z5489 u115 115),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6915,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3608,Z7799,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5119 u45 45) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R (R Z5730 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2584,Z7145,Z2584,Z2584⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4346 u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨Z1971,Z6741,Z1971,Z1971⟩,⟨Z2914,Z7364,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),Z4908,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1234,(R Z5398 u115 115),Z1234,Z1234⟩,⟨Z2166,Z6858,Z2166,Z2166⟩,⟨Z3325,Z7557,Z3325,Z3325⟩⟩,⟨⟨Z654,(R (R Z5029 u45 45) u109 109),Z654,Z654⟩,⟨Z1485,Z5518,Z1485,Z1485⟩,⟨(R (R Z2290 u76 76) u100 100),Z6955,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3670,Z7844,Z3670,Z3670⟩⟩,⟨⟨(R Z912 u114 114),Z5154,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1726 36),Z5772,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2671,Z7185,Z2671,Z2671⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4150,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5195,Z970,Z970⟩,⟨(R u36 Z1820 36),(R (R (R (R Z5823 u45 45) u109 109) u114 114) u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2717 u100 100) u115 115),Z7227,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩⟩,⟨⟨Z294,Z4514,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5325,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z6779 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z7454 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z485,Z4938,Z485,Z485⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5437 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2219,Z6879,Z2219,Z2219⟩,⟨Z3489,Z7624,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),Z5073,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1560 63),Z5614,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7055,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3776⟩⟩,⟨⟨⟨Z35,Z4201,Z35,Z35⟩,⟨Z993,Z5219,Z993,Z993⟩,⟨(R u36 Z1836 36),Z5974,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7266,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4598 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5347 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,Z6799,Z2064,Z2064⟩,⟨(R u57 Z3020 57),(R Z7475 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4959,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1388 u92 92),Z5471,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2239,Z6898,Z2239,Z2239⟩,⟨Z3534,Z7712,Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R Z5094 u45 45) u109 109),Z811,Z811⟩,⟨Z1606,(R Z5640 u114 114),Z1606,Z1606⟩,⟨(R (R Z2504 u80 80) u128 128),Z7084,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4306,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5244,Z1023,Z1023⟩,⟨Z1928,(R Z6716 u80 80),Z1928,Z1928⟩,⟨Z2878,(R Z7293 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),(R Z4686 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1221,(R (R Z5382 u45 45) u109 109),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z6823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7506,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z623 u45 45),Z4984,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5496 u114 114),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2255 12),Z6923,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3613,Z7809,Z3613,Z3613⟩⟩,⟨⟨Z879,Z5124,Z879,Z879⟩,⟨(R u65 Z1692 65),(R Z5741 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z7149,Z2620,Z2620⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4360,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1101 u54 54),(R Z5292 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1975,Z6745,Z1975,Z1975⟩,⟨Z2923,(R Z7398 u80 80),Z2923,Z2923⟩⟩,⟨⟨(R u65 Z422 65),(R Z4915 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5405 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2177,Z6862,Z2177,Z2177⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩,⟨⟨Z683,Z5039,Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5543 u45 45) u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6986,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3708⟩,⟨⟨(R Z916 u114 114),(R Z5160 u115 115),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5781 u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u36 Z2676 36),(R Z7195 u80 80),(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R (R Z5200 u45 45) u109 109),Z974,Z974⟩,⟨(R u36 Z1824 36),(R (R Z5835 u45 45) u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u117 Z2749 117),Z7239,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z298,(R Z4532 u114 114),Z298,Z298⟩,⟨(R u7 Z1143 7),(R (R Z5332 u45 45) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z6785 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z7459 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4943,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨Z2223,Z6885,Z2223,Z2223⟩,⟨Z3501,Z7637,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),Z5078,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1580,Z5622,Z1580,Z1580⟩,⟨(R (R Z2453 u109 109) u127 127),Z7061,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4232 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,Z5225,Z1002,Z1002⟩,⟨(R u36 Z1842 36),(R Z6041 u80 80),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u126 Z2813 126),Z7273,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4622 u45 45) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1195,Z5364,Z1195,Z1195⟩,⟨Z2076,Z6803,Z2076,Z2076⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7483 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4964,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1392 u92 92),Z5478,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2243,Z6903,Z2243,Z2243⟩,⟨Z3548,Z7728,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z840 65),Z5099,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5650,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z7101,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),Z5270,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6723,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,(R Z7299 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),(R Z4702 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1226,Z5387,Z1226,Z1226⟩,⟨Z2151,Z6848,Z2151,Z2151⟩,⟨(R u126 Z3207 126),Z7517,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z631,Z4989,Z631,Z631⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5506,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u36 Z2259 36),(R Z6932 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3645,Z7823,Z3645,Z3645⟩⟩,⟨⟨Z887,Z5141,Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5755 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z7158,Z2635,Z2635⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5305 u115 115),Z1109,Z1109⟩,⟨(R u7 Z1984 7),Z6751,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2929 u128 128),(R Z7411 u80 80),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4923,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5415,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z6866,Z2186,Z2186⟩,⟨Z3385,Z7599,Z3385,Z3385⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5054,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u62 Z1507 62),(R Z5554 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2391 126),Z7022,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716⟩,⟨⟨Z940,(R Z5172 u114 114),Z940,Z940⟩,⟨(R Z1763 u114 114),(R (R Z5793 u45 45) u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u36 Z2680 36),(R Z7199 u80 80),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4177,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z978 28),Z5205,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1828 36),(R Z5845 u115 115),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u117 Z2758 117),Z7258,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4566 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5337,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z6789 u80 80),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7463 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4947 u115 115),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1358,(R Z5459 u115 115),Z1358,Z1358⟩,⟨Z2230,Z6889,Z2230,Z2230⟩,⟨Z3510,Z7673,Z3510,Z3510⟩⟩,⟨⟨(R Z754 u80 80),(R Z5082 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1585,(R (R (R Z5627 u45 45) u109 109) u115 115),Z1585,Z1585⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7070 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4262,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,Z5232,Z1009,Z1009⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z6294 u80 80),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z2831,Z7278,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4632 u45 45) u109 109) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,Z5371,Z1205,Z1205⟩,⟨(R Z2081 u100 100),Z6810,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3047 121),(R Z7488 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4970,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R (R Z5483 u45 45) u109 109) u115 115),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u36 Z2247 36),Z6910,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3568,Z7777,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z5113,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5715,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2570,Z7114,Z2570,Z2570⟩,Z3861⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4334,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1070,Z5275,Z1070,Z1070⟩,⟨Z1962,Z6732,Z1962,Z1962⟩,⟨Z2907,Z7326,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z370 71),Z4904,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1230,(R (R (R Z5392 u45 45) u109 109) u115 115),Z1230,Z1230⟩,⟨(R Z2161 u46 46),Z6852,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7541,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z650 u109 109),Z5018,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R Z5513 u45 45) u109 109),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2269,(R Z6938 u80 80),Z2269,Z2269⟩,⟨Z3654,Z7828,Z3654,Z3654⟩⟩,⟨⟨Z901,(R (R Z5149 u45 45) u109 109),Z901,Z901⟩,⟨Z1706,(R (R Z5766 u45 45) u109 109),Z1706,Z1706⟩,⟨Z2667,Z7172,Z2667,Z2667⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4416,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,Z5316,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z7428 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4928,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1279 121),(R Z5426 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6870,Z2198,Z2198⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩,⟨⟨Z705,Z5060,Z705,Z705⟩,⟨(R u62 Z1515 62),Z5598,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z7032,Z2401,Z2401⟩,Z3754⟩,⟨⟨Z944,(R (R Z5178 u114 114) u115 115),Z944,Z944⟩,⟨Z1791,(R Z5804 u114 114),Z1791,Z1791⟩,⟨Z2684,Z7204,Z2684,Z2684⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4130,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u115 115),Z5190,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R (R Z5818 u45 45) u109 109) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2714 u114 114) u115 115),Z7223,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩⟩,⟨⟨Z289,(R Z4448 u114 114),Z289,Z289⟩,⟨(R Z1128 u94 94),(R Z5321 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z6763,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z7442 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨(R u28 Z1302 28),Z5434,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2214,Z6875,Z2214,Z2214⟩,⟨Z3456,Z7619,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z5068 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R Z2423 u45 45),Z7048,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4192,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z987 28),(R (R Z5214 u45 45) u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1833 36),(R Z5866 u115 115),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7263,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4590 u45 45) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5344 u45 45) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2047 36),Z6794,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7472 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4955,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1385,(R Z5467 u114 114),Z1385,Z1385⟩,⟨Z2236,Z6895,Z2236,Z2236⟩,⟨Z3522,Z7683,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z776 12),Z5089,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1603 u127 127),Z5635,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2491,(R Z7078 u80 80),Z2491,Z2491⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4280,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1020 u92 92),Z5240,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1919 u109 109),Z6641,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2854 117),Z7288,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z5377 u115 115),Z1217,Z1217⟩,⟨(R u121 Z2117 121),Z6816,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),Z7498,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4980,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5491,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u12 Z2252 12),Z6918,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3609,Z7800,Z3609,Z3609⟩⟩,⟨⟨Z864,Z5120,Z864,Z864⟩,⟨(R u1 Z1666 1),Z5736,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u54 54),Z7146,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3873⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4350 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1087,(R (R (R Z5286 u45 45) u109 109) u114 114),Z1087,Z1087⟩,⟨Z1972,Z6742,Z1972,Z1972⟩,⟨Z2916,Z7384,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z415 65),Z4911,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨Z2167,Z6859,Z2167,Z2167⟩,⟨Z3326,Z7564,Z3326,Z3326⟩⟩,⟨⟨Z657,(R (R (R Z5031 u45 45) u109 109) u115 115),Z657,Z657⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨(R Z2291 u76 76),Z6965,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3672,Z7847,Z3672,Z3672⟩⟩,⟨⟨(R Z913 u114 114),Z5155,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1729,(R (R Z5774 u114 114) u115 115),Z1729,Z1729⟩,⟨(R u36 Z2672 36),(R Z7189 u80 80),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4154,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5197,Z971,Z971⟩,⟨(R u36 Z1821 36),(R (R (R Z5825 u45 45) u109 109) u114 114),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7232,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z295,Z4516,Z295,Z295⟩,⟨(R u7 Z1137 7),Z5327,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z6780 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z7455 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,Z4939,Z486,Z486⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5438 u115 115),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2220,Z6880,Z2220,Z2220⟩,⟨Z3491,Z7625,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),Z5074,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1566 63),Z5615,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7056,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z5220,Z997,Z997⟩,⟨(R u36 Z1837 36),Z6006,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7267,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4602 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5349,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,Z6800,Z2070,Z2070⟩,⟨(R u57 Z3021 57),(R Z7476 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4960 u114 114),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R Z1389 u92 92),Z5474,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2240,Z6899,Z2240,Z2240⟩,⟨Z3545,Z7719,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z5095,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1607 28),(R Z5641 u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7087,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4308,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5245,Z1044,Z1044⟩,⟨Z1931,Z6717,Z1931,Z1931⟩,⟨Z2884,(R Z7294 u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z343 7),(R Z4688 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z5383,Z1222,Z1222⟩,⟨(R Z2131 u109 109),Z6828,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3121 u92 92),Z7508,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4985 u114 114),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1407 28),(R Z5497 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2256 36),Z6924,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩,⟨⟨Z882,Z5125,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5745 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7153,Z2623,Z2623⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4361,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5298 u114 114) u115 115),Z1103,Z1103⟩,⟨Z1976,Z6746,Z1976,Z1976⟩,⟨(R Z2925 u128 128),(R Z7400 u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4919,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5406 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,Z6863,Z2180,Z2180⟩,⟨Z3378,Z7585,Z3378,Z3378⟩⟩,⟨⟨Z685,Z5040,Z685,Z685⟩,⟨(R (R Z1498 u94 94) u125 125),Z5544,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z6988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨Z917,Z5163,Z917,Z917⟩,⟨(R Z1760 u100 100),Z5786,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2677,(R Z7196 u80 80),Z2677,Z2677⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4168 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z975 28),Z5201,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1825 36),(R (R Z5838 u114 114) u115 115),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u117 Z2752 117),Z7242,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4546,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5333,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6786 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z7460 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4944 u45 45) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1346 28),Z5455,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2224,(R Z6886 u80 80),Z2224,Z2224⟩,⟨Z3503,Z7639,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),Z5079,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,Z5623,Z1581,Z1581⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,Z5228,Z1003,Z1003⟩,⟨(R u36 Z1843 36),Z6162,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u126 Z2818 126),Z7274,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4624 u45 45) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R Z5367 u114 114),Z1197,Z1197⟩,⟨(R Z2077 u100 100),Z6804,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7484 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4966,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨(R u36 Z2244 36),Z6905,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3550,Z7769,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),Z5100,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1623 28),(R Z5711 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u57 Z2515 57),Z7107,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4326,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5271 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6725,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7300 u80 80),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4704 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1227,Z5388,Z1227,Z1227⟩,⟨(R Z2157 u46 46),Z6849,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7518,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z646,Z5005,Z646,Z646⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5510,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),(R Z6933 u80 80),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3649,Z7824,Z3649,Z3649⟩⟩,⟨⟨Z891,(R Z5142 u114 114),Z891,Z891⟩,⟨(R u65 Z1701 65),(R Z5756 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,Z7162,Z2637,Z2637⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4369,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5310,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6755,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2930 u128 128),(R Z7415 u80 80),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z436,Z4924,Z436,Z436⟩,⟨(R u121 Z1274 121),Z5418,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z6867,Z2187,Z2187⟩,⟨Z3386,Z7601,Z3386,Z3386⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5057,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u62 Z1509 62),(R (R Z5564 u45 45) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z7023,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3718⟩,⟨⟨Z941,(R Z5173 u115 115),Z941,Z941⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5794 u45 45) u109 109),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2681,(R Z7200 u80 80),Z2681,Z2681⟩,(R Z4098 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4179,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z979 28),Z5206,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1829 36),Z5850,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u117 Z2761 117),Z7259,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4568 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5338,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,(R Z6790 u80 80),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7466 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z535,Z4949,Z535,Z535⟩,⟨Z1378,Z5461,Z1378,Z1378⟩,⟨Z2232,Z6890,Z2232,Z2232⟩,⟨Z3515,Z7674,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z769 12),(R Z5083 u115 115),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1590,(R (R Z5629 u45 45) u109 109),Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7073 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4264,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1012,Z5233,Z1012,Z1012⟩,⟨Z1898,(R Z6329 u80 80),Z1898,Z1898⟩,⟨(R u63 Z2833 63),Z7283,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4642 u45 45) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,Z5373,Z1207,Z1207⟩,⟨(R Z2082 u100 100),Z6811,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3048 121),Z7490,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4972,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1398 28),(R (R Z5485 u45 45) u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2248,Z6911,Z2248,Z2248⟩,⟨Z3570,Z7780,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),Z5116,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5718,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2576,Z7120,Z2576,Z2576⟩,Z3862⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4335,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1076,(R Z5279 u114 114),Z1076,Z1076⟩,⟨Z1963,(R Z6733 u80 80),Z1963,Z1963⟩,⟨Z2908,Z7329,Z2908,Z2908⟩⟩,⟨⟨(R Z386 u80 80),Z4905,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1231,(R (R Z5394 u45 45) u109 109),Z1231,Z1231⟩,⟨(R Z2162 u46 46),Z6854,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7547,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z5019,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1416 28),Z5514,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2271,(R Z6939 u80 80),Z2271,Z2271⟩,⟨Z3656,Z7829,Z3656,Z3656⟩⟩,⟨⟨Z902,Z5150,Z902,Z902⟩,⟨Z1712,(R Z5768 u114 114),Z1712,Z1712⟩,⟨Z2668,(R Z7173 u80 80),Z2668,Z2668⟩,Z3885⟩⟩,⟨⟨⟨Z247,Z4429,Z247,Z247⟩,⟨(R Z1123 u94 94),Z5317,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7435 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4929 u45 45) u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),Z5428,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6871,Z2207,Z2207⟩,⟨Z3446,Z7607,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),Z5062,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1516 62),Z5599,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2407 63),Z7037,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3756⟩,⟨⟨Z945,(R Z5180 u114 114),Z945,Z945⟩,⟨Z1802,(R Z5805 u114 114),Z1802,Z1802⟩,⟨(R u36 Z2685 36),Z7206,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4138,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u115 115),Z5193,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R Z1817 u115 115),(R (R Z5820 u45 45) u109 109),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z7224,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩⟩,⟨⟨Z290,Z4457,Z290,Z290⟩,⟨Z1129,(R Z5322 u115 115),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z6764 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z7443 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,Z4935,Z483,Z483⟩,⟨Z1313,(R (R Z5435 u45 45) u109 109),Z1313,Z1313⟩,⟨Z2216,Z6876,Z2216,Z2216⟩,⟨Z3458,Z7620,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),Z5070,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5611 u114 114),Z1554,Z1554⟩,⟨Z2432,Z7050,Z2432,Z2432⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4194,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z988 28),(R Z5216 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1834 36),Z5962,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7264,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4592 u45 45) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5345,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z6795,Z2058,Z2058⟩,⟨Z3018,(R Z7473 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z544 u76 76),Z4956,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1386,(R Z5468 u115 115),Z1386,Z1386⟩,⟨Z2237,Z6896,Z2237,Z2237⟩,⟨Z3524,Z7699,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z777 12),Z5091,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1604 u127 127),Z5636,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2501 u128 128),(R Z7079 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4292 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1021 u92 92),(R Z5241 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R u117 Z2855 117),Z7290,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4674 u114 114) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1219,Z5379,Z1219,Z1219⟩,⟨(R u121 Z2119 121),Z6817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3105,Z7499,Z3105,Z3105⟩⟩,⟨⟨Z620,Z4981,Z620,Z620⟩,⟨(R u28 Z1403 28),Z5492,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2253 36),Z6919,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3610,Z7801,Z3610,Z3610⟩⟩,⟨⟨Z875,(R Z5121 u114 114),Z875,Z875⟩,⟨(R u1 Z1672 1),(R (R Z5738 u114 114) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u54 54),Z7147,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4352 u115 115),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1088,(R (R (R Z5287 u45 45) u109 109) u115 115),Z1088,Z1088⟩,⟨Z1973,Z6743,Z1973,Z1973⟩,⟨Z2917,Z7385,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4913 u45 45) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2173,Z6860,Z2173,Z2173⟩,⟨Z3331,Z7566,Z3331,Z3331⟩⟩,⟨⟨Z663,(R Z5036 u114 114),Z663,Z663⟩,⟨(R (R Z1495 u94 94) u125 125),Z5532,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6976,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3675,Z7849,Z3675,Z3675⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z5157 u45 45) u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1743,(R Z5776 u114 114),Z1743,Z1743⟩,⟨(R u36 Z2674 36),(R Z7193 u80 80),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4160 u45 45) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z972 28),Z5198,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1822 36),(R (R (R Z5826 u45 45) u109 109) u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u117 Z2746 117),Z7234,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z296,(R (R Z4524 u45 45) u109 109),Z296,Z296⟩,⟨(R u7 Z1139 7),Z5329,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6782 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z7456 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4941,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u94 94),Z5440,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2221,Z6881,Z2221,Z2221⟩,⟨Z3498,Z7627,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),Z5075,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1568 63),(R Z5619 u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7059,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5222,Z999,Z999⟩,⟨(R u36 Z1838 36),Z6022,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7268,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4610,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5350,Z1182,Z1182⟩,⟨Z2071,Z6801,Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z7481 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4961 u115 115),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1390 u92 92),(R Z5475 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,Z6900,Z2241,Z2241⟩,⟨Z3546,Z7720,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z5096 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1611 28),(R Z5644 u115 115),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7089,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),Z5266,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1937,Z6719,Z1937,Z1937⟩,⟨Z2885,(R Z7295 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z344 7),(R Z4698 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,(R Z5384 u114 114),Z1223,Z1223⟩,⟨Z2136,Z6833,Z2136,Z2136⟩,⟨(R (R Z3123 u92 92) u128 128),Z7514,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z626,(R Z4986 u115 115),Z626,Z626⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5500 u115 115),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6925,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3642,Z7812,Z3642,Z3642⟩⟩,⟨⟨Z883,Z5138,Z883,Z883⟩,⟨(R u65 Z1695 65),Z5750,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z7154,Z2632,Z2632⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5301 u114 114),Z1106,Z1106⟩,⟨Z1977,Z6748,Z1977,Z1977⟩,⟨(R Z2926 u128 128),(R Z7405 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4921,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5409 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,Z6864,Z2183,Z2183⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨Z696,(R Z5044 u114 114),Z696,Z696⟩,⟨(R Z1499 u125 125),(R Z5546 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z7003,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712⟩,⟨⟨Z926,(R (R (R Z5166 u45 45) u109 109) u114 114),Z926,Z926⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5790 u45 45) u109 109) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u36 Z2678 36),(R Z7197 u80 80),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4170 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5202 u114 114),Z976,Z976⟩,⟨(R u36 Z1826 36),(R Z5840 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u117 Z2755 117),Z7244,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4560 u45 45) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5334 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6787 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7461 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z492 u76 76),Z4945,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1347 28),Z5457,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2225,Z6887,Z2225,Z2225⟩,⟨Z3505,Z7654,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5080 u45 45) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,(R (R Z5625 u45 45) u109 109),Z1582,Z1582⟩,⟨Z2463,(R Z7068 u80 80),Z2463,Z2463⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4254,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R Z5229 u114 114),Z1006,Z1006⟩,⟨(R u36 Z1844 36),(R Z6174 u80 80),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2825,Z7275,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4628 u45 45) u109 109) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,(R Z5368 u115 115),Z1200,Z1200⟩,⟨(R Z2078 u100 100),Z6807,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3032 57),(R Z7485 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4968,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 Z1395 28),(R (R Z5481 u45 45) u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2245,Z6906,Z2245,Z2245⟩,⟨Z3564,Z7771,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),Z5102,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5712 u115 115),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7110,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4330,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5272 u115 115),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z6726,Z1951,Z1951⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7301 u80 80),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4722,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R (R Z5390 u45 45) u109 109),Z1228,Z1228⟩,⟨(R Z2159 u46 46),Z6850,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3231 63),Z7520,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z647 u109 109),(R Z5015 u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1412 28),Z5511,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u12 Z2261 12),(R Z6934 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3651,Z7825,Z3651,Z3651⟩⟩,⟨⟨Z892,Z5145,Z892,Z892⟩,⟨(R u65 Z1703 65),Z5758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z7167,Z2639,Z2639⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,Z5313,Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6756,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z7417 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4926,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5422,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z6868,Z2189,Z2189⟩,⟨Z3388,Z7602,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u94 94),Z5058,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1510 62),(R Z5575 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z7024,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3719⟩,⟨⟨Z942,Z5175,Z942,Z942⟩,⟨(R u36 Z1768 36),Z5800,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u36 Z2682 36),Z7202,(R u36 Z2682 36),(R u36 Z2682 36)⟩,(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4180,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z981 28),Z5208,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1830 36),(R (R Z5854 u114 114) u115 115),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u117 Z2764 117),Z7260,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4570 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5341,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2041 36),(R Z6791 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7467 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z538,Z4950,Z538,Z538⟩,⟨Z1379,Z5464,Z1379,Z1379⟩,⟨Z2233,Z6892,Z2233,Z2233⟩,⟨Z3517,Z7675,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z770 12),Z5085,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1591,(R (R Z5630 u45 45) u109 109),Z1591,Z1591⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7074 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4274,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1015,Z5236,Z1015,Z1015⟩,⟨(R u117 Z1900 117),(R Z6341 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u63 Z2834 63),Z7284,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4644 u45 45) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z5374 u45 45) u109 109),Z1210,Z1210⟩,⟨Z2083,Z6812,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z7492,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4973 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1399 28),(R (R Z5486 u45 45) u109 109),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u12 Z2249 12),Z6912,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3581,Z7789,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z853 65),Z5117,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5719 u114 114),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2581 u54 54),Z7122,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3863⟩⟩,⟨⟨⟨Z179,(R (R Z4340 u45 45) u109 109),Z179,Z179⟩,⟨Z1077,(R Z5280 u115 115),Z1077,Z1077⟩,⟨Z1966,Z6735,Z1966,Z1966⟩,⟨Z2910,Z7337,Z2910,Z2910⟩⟩,⟨⟨Z387,Z4906,Z387,Z387⟩,⟨Z1232,(R (R Z5395 u45 45) u109 109),Z1232,Z1232⟩,⟨Z2163,Z6856,Z2163,Z2163⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7548,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R (R Z5021 u45 45) u109 109),Z652,Z652⟩,⟨Z1447,(R Z5515 u114 114),Z1447,Z1447⟩,⟨Z2274,(R Z6940 u80 80),Z2274,Z2274⟩,⟨Z3658,Z7830,Z3658,Z3658⟩⟩,⟨⟨Z904,(R Z5151 u114 114),Z904,Z904⟩,⟨(R u36 Z1723 36),(R Z5769 u115 115),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2669 36),Z7179,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4053⟩⟩,⟨⟨⟨Z267,Z4431,Z267,Z267⟩,⟨(R Z1124 u94 94),Z5318,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z6760,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7438 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1288,Z5429,Z1288,Z1288⟩,⟨Z2210,Z6872,Z2210,Z2210⟩,⟨Z3447,Z7612,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z5063,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1518 62),(R Z5602 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2409 63),(R Z7038 u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3757⟩,⟨⟨Z948,(R Z5181 u114 114),Z948,Z948⟩,⟨(R Z1813 u100 100),(R Z5809 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2686 36),Z7219,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29864 ok29864)
