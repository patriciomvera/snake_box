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
private def s31123 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116555078336523) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 131953610063972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 1130525565549002822) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074449) (lf 7453367415764194721854) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 24740152582149) (lf 98967590600748) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 1117024663211212884) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7231916385199915925512) (lf 46734814781461) (lf 46734814781461)) (lf 7986864191)) (node (node (lf 12013756563) (lf 98967590060076) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1130494775330652172) (lf 1531963) (lf 1531963)) (node (lf 6375956507) (lf 7231979437793722482700) (lf 6375956507) (lf 6375956507)) (lf 3342663)) (node (node (lf 10478020865789331144716) (lf 954875283268862028) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 116561924366530) (lf 127551201411104) (lf 116561924366530) (lf 116561924366530)) (node (lf 1908841) (lf 1044926379994693664) (lf 1908841) (lf 1908841)) (lf 3375485))) (node (node (node (lf 1335443) (lf 16644137062) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 1117010367815008314) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465223) (lf 1071984262515638376) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 8781650082664010203198) (lf 811091) (lf 811091))) (node (node (lf 7527046286980976582794) (lf 12080971878) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 1080987063388242016) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 8781532959386884407304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3482023)) (node (node (lf 954862087519248516) (lf 8855274919476792344620) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1126004372998013082) (lf 1130507970007253012) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338135) (lf 8191291198819703324692) (lf 6510338135) (lf 6510338135)) (lf 3359063)) (node (node (lf 6375596059) (lf 1053959972629332054) (lf 6375596059) (lf 6375596059)) (node (lf 7047012421) (lf 1130511269750145062) (lf 7047012421) (lf 7047012421)) (node (lf 1630361895557480490) (lf 972885277557686304) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136349911932956))) (node (node (node (lf 13221601413) (lf 837768497206870044) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 8265105227498765598796) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 7969660047360073564168) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8191291226307494019142) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 136353133428812) (lf 1695879) (lf 1695879)) (node (lf 132503030800529) (lf 1117024664687607914) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804653068487) (lf 666609712812425228) (lf 135804653068487) (lf 135804653068487)) (lf 3440925)) (node (node (lf 188425) (lf 963864885103083564) (lf 188425) (lf 188425)) (node (lf 105015844126878) (lf 1130517865746268182) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457315872) (lf 7305766419586253045782) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424613)) (node (node (lf 794657) (lf 136355146793066) (lf 794657) (lf 794657)) (node (lf 7047094281) (lf 1130525563669954602) (lf 7047094281) (lf 7047094281)) (node (lf 15906726093) (lf 7969759141945038684196) (lf 15906726093) (lf 15906726093)) (lf 94567328956460))) (node (node (node (lf 756683911430455428) (lf 8264979100320919928860) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672508964) (lf 8265105231896812109908) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132506252353681) (lf 792708304429383688) (lf 132506252353681) (lf 132506252353681)) (lf 16577650871)) (node (node (lf 9731940489) (lf 128654135607396) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 1130500272620437512) (lf 99517816152213) (lf 99517816152213)) (node (lf 729175) (lf 6493929530858903093260) (lf 729175) (lf 729175)) (lf 3375405)) (node (node (lf 3959676955) (lf 1117024660526858284) (lf 3959676955) (lf 3959676955)) (node (lf 13624713411) (lf 1130525562596212762) (lf 13624713411) (lf 13624713411)) (node (lf 128658095751330) (lf 8191327228716233981974) (lf 128658095751330) (lf 128658095751330)) (lf 3342703)) (node (node (lf 55528357404677) (lf 136353133543500) (lf 55528357404677) (lf 55528357404677)) (node (lf 1053955576194228362) (lf 1130522266477199422) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131957436268718) (lf 7969786166841337839658) (lf 131957436268718) (lf 131957436268718)) (lf 12214952038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152148201483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 16644489318) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306155323589) (lf 1130522267282505802) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 8560172060188781084734) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 81000833945388945089052676) (lf 954857690277511212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 8855446079352376918102) (lf 7449485359) (lf 7449485359)) (node (lf 102762974708232082422267924) (lf 7231979435594699227144) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 210014640652350)) (node (node (lf 99516339626131) (lf 837769597792239660) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115755) (lf 1130511268005314572) (lf 34638576115755) (lf 34638576115755)) (node (lf 190221820444698) (lf 675621310113693716) (lf 190221820444698) (lf 190221820444698)) (lf 3293515)) (node (node (lf 86321998758028) (lf 1053954475071193164) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561924366468) (lf 1130494776941264932) (lf 116561924366468) (lf 116561924366468)) (node (lf 7584161893) (lf 972874282441244704) (lf 7584161893) (lf 7584161893)) (lf 3473789))) (node (node (node (lf 1089541) (lf 774711505353801756) (lf 1089541) (lf 1089541)) (node (lf 1044931881915957412) (lf 1053944574500438074) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989323) (lf 630578716770140168) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 8191246189211708604484) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 116560447733844) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 136354475065440) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 8560181037701221892104) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 118209782145171) (lf 8265060173910305767468) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 1130525562193559572) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 882787994900365334) (lf 123710025162911) (lf 123710025162911)) (lf 3359067)) (node (node (lf 10671579287) (lf 123157382742112) (lf 10671579287) (lf 10671579287)) (node (lf 5436399625) (lf 1130522264866586662) (lf 5436399625) (lf 5436399625)) (node (lf 130307900334251) (lf 936857579513495584) (lf 130307900334251) (lf 130307900334251)) (lf 116559507939412))) (node (node (node (lf 7231862348606289805445) (lf 98966516301852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 1117010369022967884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 6493929528659879837704) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 8781623065464292442182) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574581133446) (lf 1053958872312397908) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026295952) (lf 137999850315814) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571270) (lf 6493920523659648335884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227941)) (node (node (lf 270357) (lf 1008900881242652716) (lf 270357) (lf 270357)) (node (lf 4228358193) (lf 1130534358420930582) (lf 4228358193) (lf 4228358193)) (node (lf 123709890961617) (lf 8781505945485701529622) (lf 123709890961617) (lf 123709890961617)) (lf 3408231)) (node (node (lf 2886000675) (lf 963872587053187130) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130507971886301232) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 8781650068370359042084) (lf 15906480301) (lf 15906480301)) (lf 12080431115))) (node (node (node (lf 92368641532038) (lf 918820092602056732) (lf 92368641532038) (lf 92368641532038)) (node (lf 97318390292621) (lf 1117010369559838804) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 936823494652723208) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 136905708437736)) (node (node (lf 14026940553) (lf 131952670539878) (lf 14026940553) (lf 14026940553)) (node (lf 134152566636692) (lf 1130514566271811592) (lf 134152566636692) (lf 134152566636692)) (node (lf 794713) (lf 6272586616372495335436) (lf 794713) (lf 794713)) (lf 3178801)) (node (node (lf 6862900449933387776138) (lf 12215287908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 137999849668640) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170596) (lf 855768595756744730) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3457393)) (node (node (lf 99517413499043) (lf 116560447193172) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 1130512371275055172) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344681134) (lf 8781505956480817807402) (lf 131407344681134) (lf 131407344681134)) (lf 16644489351)))) (node (node (node (node (lf 1335429) (lf 16644137060) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 7822338323837052616762) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898132676) (lf 1130534361910591562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587504) (lf 8560181067388035842110) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112711552868493) (lf 1080958479844114476) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 1080981565830103126) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 8560145008904202862600) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 117108525670533) (lf 1008906383632629804) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455804051482) (lf 1130525561656688652) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305037) (lf 7305604288900155785236) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 120956816359564) (lf 1008922876843917396) (lf 120956816359564) (lf 120956816359564)) (node (lf 118211393151171) (lf 1130512369127571492) (lf 118211393151171) (lf 118211393151171)) (node (lf 16644907176) (lf 936853181466918944) (lf 16644907176) (lf 16644907176)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 136350717411356) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 136351924928570) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 7674476113383164837896) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 8560226106682844512324) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 12215189606) (lf 1302673) (lf 1302673)) (node (lf 62125695672337) (lf 128649974825060) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 8191291192222633558024) (lf 119311441748119) (lf 119311441748119)) (lf 3260687)) (node (node (lf 963870385950048390) (lf 7896161321232462676012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 1130493676490096662) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 999881586956828694) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490139)) (node (node (lf 14966579351) (lf 12080431204) (lf 14966579351) (lf 14966579351)) (node (lf 5973352517) (lf 1130500274902138922) (lf 5973352517) (lf 5973352517)) (node (lf 131407411765419) (lf 999913472794427424) (lf 131407411765419) (lf 131407411765419)) (lf 11275395174))) (node (node (node (lf 581639) (lf 136351522717724) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 112157031956556) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 7674521149379438624776) (lf 7584096337) (lf 7584096337)) (node (lf 2007253) (lf 8191327260602071187536) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 117659019296854) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 138003608412254) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 7453151215494289850380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260711)) (node (node (lf 270345) (lf 1053936877919043628) (lf 270345) (lf 270345)) (node (lf 499761) (lf 1130496975293464602) (lf 499761) (lf 499761)) (node (lf 123709958062288) (lf 8560172038198548529174) (lf 123709958062288) (lf 123709958062288)) (lf 3391851)) (node (node (lf 11476967587) (lf 1053944579600760890) (lf 11476967587) (lf 11476967587)) (node (lf 7181295691) (lf 1130517867491098672) (lf 7181295691) (lf 7181295691)) (node (lf 7584211051) (lf 7305793449980110340134) (lf 7584211051) (lf 7584211051)) (lf 102266796335162))) (node (node (node (lf 221195) (lf 1008892085149630492) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1053958868151599188) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 1071931485487104008) (lf 696403) (lf 696403)) (lf 2056427)) (node (node (lf 1812127763) (lf 136355549347952) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1130531058946473992) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 747674506507845644) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 837756402512576650) (lf 16644489396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8338874188302428700867) (lf 138001863180320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 7231979445490303877146) (lf 61029942616103) (lf 61029942616103)) (lf 3359091)) (node (node (lf 99517413499013) (lf 1008923976489762902) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104516) (lf 1130522266879852612) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 7305793455477668479024) (lf 62129856716849) (lf 62129856716849)) (lf 102263910350906)))) (node (node (node (node (lf 1597575) (lf 131948912361483) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 7896161328929044070458) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854107422429315212) (lf 1130531064315183192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 8191291221909447508030) (lf 974965) (lf 974965))) (node (node (lf 112711552966797) (lf 116560313516116) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 1117021364810498134) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 7674728314962298044424) (lf 121510330671253) (lf 121510330671253)) (lf 3260675)) (node (node (lf 954848892909928580) (lf 8264979109117012951084) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 137998641659924) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 936830091722489876) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 4228128799) (lf 1080980470881976404) (lf 4228128799) (lf 4228128799)) (node (lf 117661570228358) (lf 1130534359360454692) (lf 117661570228358) (lf 117661570228358)) (node (lf 58830516477995) (lf 1071961172301299744) (lf 58830516477995) (lf 58830516477995)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 774704904660156444) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 954875277900152908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 7010429355525432049672) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 8781695121958818873412) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1053944578661236794) (lf 1433739) (lf 1433739)) (node (lf 132503030849705) (lf 136355548889188) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415303) (lf 8560289124092278980616) (lf 135804250415303) (lf 135804250415303)) (lf 3293463)) (node (node (lf 188437) (lf 8634031084182186917932) (lf 188437) (lf 188437)) (node (lf 105015911309471) (lf 1130507970141470742) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018337) (lf 6494019608349008805910) (lf 53332690018337) (lf 53332690018337)) (lf 3490145)) (node (node (lf 270365) (lf 128654940913766) (lf 270365) (lf 270365)) (node (lf 5973254153) (lf 1130512369530224682) (lf 5973254153) (lf 5973254153)) (node (lf 9224444023324234301610) (lf 1044953867785797664) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 128654135877738))) (node (node (node (lf 1630343) (lf 1053942378832674844) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 1080976068271980620) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353743) (lf 8781325793804024987656) (lf 132506252353743) (lf 132506252353743)) (node (lf 974935) (lf 8560289168072744091736) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 1053965469382164576) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 137997836353544) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 8559955859918876213260) (lf 5973401685) (lf 5973401685)) (lf 3195179)) (node (node (lf 1269787) (lf 1080958476085936172) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1130512368456482842) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 8560181045397803286550) (lf 7181475939) (lf 7181475939)) (lf 3211631)) (node (node (lf 12013854883) (lf 1008918478931624012) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 1130511271360757822) (lf 129206375243971) (lf 129206375243971)) (node (lf 110620845065368920025317422) (lf 8560199068592405823526) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123157517230176))) (node (node (node (lf 1269899) (lf 1053928081826037788) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 1080980466318491732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 7305658325498614562824) (lf 14295916691) (lf 14295916691)) (lf 2056413)) (node (node (lf 14161191059) (lf 954862088592457772) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 1130485979237498892) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354006221012) (lf 936825693675978764) (lf 136354006221012) (lf 136354006221012)) (lf 3162439)) (node (node (lf 15944730714125) (lf 102266661814330) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778691653) (lf 114357061681184) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 792723697592205344) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 1368103) (lf 1080987068085960800) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1130514570432561222) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792661942320) (lf 8560262124484747264048) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 136351925231674))))) (node (node (node (node (node (lf 286731) (lf 136353670062164) (lf 286731) (lf 286731)) (node (lf 96218610196643) (lf 16644489316) (lf 96218610196643) (lf 96218610196643)) (node (lf 130305886871749) (lf 1130531063107223622) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192074417) (lf 7674728344649111994430) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 42334217707533) (lf 100067102228524) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719403) (lf 1008923970986836054) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 7305703361494888349704) (lf 48933972254741) (lf 48933972254741)) (lf 7986733119)) (node (node (lf 7748434236364146507923) (lf 1053941280394788908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399019) (lf 1130496974353940492) (lf 34638710399019) (lf 34638710399019)) (node (lf 5570650139) (lf 7453340366678639755276) (lf 5570650139) (lf 5570650139)) (lf 3408201)) (node (node (lf 86322065875085) (lf 1008918478797406284) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 138004279394336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243941) (lf 1071950177184858144) (lf 62129454243941) (lf 62129454243941)) (lf 3391869))) (node (node (node (lf 1597587) (lf 136355146424426) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 8634085135074296856634) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 1130534363923857512) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8781695118660283990078) (lf 811059) (lf 811059))) (node (node (lf 7527046286980775231620) (lf 128654941421674) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 136354475049056) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 7674737322161552801800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3383707)) (node (node (lf 1237015) (lf 1116994973712465964) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 1130512368053829652) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778327) (lf 8781623037976501747732) (lf 778327) (lf 778327)) (lf 3408215)) (node (node (lf 4228112407) (lf 1080981570393604182) (lf 4228112407) (lf 4228112407)) (node (lf 4765294601) (lf 1130512369261789222) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245347) (lf 999906875724562464) (lf 131407546245347) (lf 131407546245347)) (lf 12080971915))) (node (node (node (lf 11074183301) (lf 918833290499686428) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 963882477154910284) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 8191020976244990836744) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8560226107782356140102) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 1008922876038611028) (lf 1433759) (lf 1433759)) (node (lf 797232803100295312) (lf 137998105485324) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976533143) (lf 6051198665889813790732) (lf 122609976533143) (lf 122609976533143)) (lf 3490077)) (node (node (lf 5972877321) (lf 8634040091381441675308) (lf 5972877321) (lf 5972877321)) (node (lf 105015575691422) (lf 1130522263792844822) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457250336) (lf 7674701301061115166742) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 1335331) (lf 136355549446256) (lf 1335331) (lf 1335331)) (node (lf 7047159817) (lf 1130531061228175402) (lf 7047159817) (lf 7047159817)) (node (lf 15906726061) (lf 7969786163542802956324) (lf 15906726061) (lf 15906726061)) (lf 1053936880133685292))) (node (node (node (lf 79174032212100) (lf 8633913981795782049820) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068316684945203691532) (lf 963886875335639124) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080987069898670284) (lf 855758700152094728) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 136356019486902)) (node (node (lf 11879456909) (lf 131952670539876) (lf 11879456909) (lf 11879456909)) (node (lf 134152566751396) (lf 1130507969201946632) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288981) (lf 7231799293808627335180) (lf 6510288981) (lf 6510288981)) (lf 3391789)) (node (node (lf 85231410240267290920763402) (lf 116560447832148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1130531060154433562) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 8560262110191096102934) (lf 57731139264581) (lf 57731139264581)) (lf 3375473)) (node (node (lf 1315075282931302404) (lf 963886880704348244) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1053954476615417994) (lf 1130525565012131902) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317913600174) (lf 7231979454286396899370) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 128655075401834)))) (node (node (node (node (lf 1106053) (lf 136354475368544) (lf 1106053) (lf 1106053)) (node (lf 783718705347707014) (lf 1080992565644099690) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 999910175803162698) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 8781532989073698357310) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81000834017446539126980612) (lf 1008900885806055468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1117015867252277334) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 7305766411889671651336) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 210014640521278)) (node (node (lf 117108525670547) (lf 918834391085056044) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576115739) (lf 1130512367516958732) (lf 34638576115739) (lf 34638576115739)) (node (lf 190221015138330) (lf 7010438369321756573716) (lf 190221015138330) (lf 190221015138330)) (lf 3375437)) (node (node (lf 120956816408724) (lf 1080976072835465292) (lf 120956816408724) (lf 120956816408724)) (node (lf 1630279) (lf 1130496975964553252) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 1071953475719790624) (lf 136905372803241) (lf 136905372803241)) (lf 3506557))) (node (node (node (lf 872488965) (lf 98967322066972) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 136351924912186) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731147) (lf 6124949611188743929864) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 8560181070686570725444) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 117659959361622) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 8855491120846208843872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 8781541966586139164680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 118209782210711) (lf 918828888695078956) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 1130534358286712852) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 891795194289324054) (lf 123160269340878) (lf 123160269340878)) (lf 3391835)) (node (node (lf 12819095707) (lf 1053965470187470944) (lf 12819095707) (lf 12819095707)) (node (lf 7047159879) (lf 1130525563401519142) (lf 7047159879) (lf 7047159879)) (node (lf 130307900137643) (lf 999907975236206624) (lf 130307900137643) (lf 130307900137643)) (lf 123156577706080))) (node (node (node (lf 73735) (lf 98966516318236) (lf 73735) (lf 73735)) (node (lf 8633913991695816810634) (lf 1008918473428697164) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6510223437) (lf 7010438362724686807048) (lf 6510223437) (lf 6510223437)) (node (lf 958565) (lf 8560289158177139441734) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 1080980470076670036) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 138000118751274) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8191327264458147414166) (lf 7010429357724455305228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407)) (node (node (lf 172041) (lf 1008900881376870444) (lf 172041) (lf 172041)) (node (lf 516145) (lf 137999044313114) (lf 516145) (lf 516145)) (node (lf 1013431976714764496) (lf 7305793441184017317910) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424615)) (node (node (lf 3422904355) (lf 1008908583326974010) (lf 3422904355) (lf 3422904355)) (node (lf 5302231115) (lf 1103489672657010736) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218401956012) (lf 7231979452087373643814) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 12080734310))) (node (node (node (lf 92368641532036) (lf 8633995046589074866204) (lf 92368641532036) (lf 92368641532036)) (node (lf 130304007577771) (lf 1008922871475208276) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898653840) (lf 972852292208558088) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 136905708437720)) (node (node (lf 14027202705) (lf 16644374630) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 1130517864806744072) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 7010456379322219577356) (lf 123709622509781) (lf 123709622509781)) (lf 3211569)) (node (node (lf 711654513434574986) (lf 12215287910) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 138000118136864) (lf 15235342531) (lf 15235342531)) (node (lf 13134604253569890156580) (lf 882790193923620890) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3482023)) (node (node (lf 99517413531813) (lf 1053958873251922004) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921869) (lf 1130514570298343492) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 8781695107665167712298) (lf 1974385) (lf 1974385)) (lf 918836583665713159)))) (node (node (node (node (lf 1597573) (lf 128649974824967) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 918836585276473402) (lf 97318121824421) (lf 97318121824421)) (node (lf 8117504253868195217548) (lf 1130525566220091472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919390896) (lf 8781541996272953114686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95118293049477) (lf 136350985945132) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 136353803960406) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8781505937789120135176) (lf 121510599237829) (lf 121510599237829)) (lf 3219847)) (node (node (lf 117110136348821) (lf 1053942379906416684) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455803985946) (lf 1130534357749841932) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101304989) (lf 855765297221861396) (lf 15101304989) (lf 15101304989)) (lf 3539277)) (node (node (lf 1302559) (lf 116560312959060) (lf 1302559) (lf 1302559)) (node (lf 963883583311200390) (lf 1130514568150859812) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 972881979022753824) (lf 1925227) (lf 1925227)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 810742501396021276) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 8855491099955487916090) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 5534689829625983565832) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 8191327254005001420868) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 131953610522736) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 131948912361572) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881991) (lf 8560226073697495678984) (lf 122610110881991) (lf 122610110881991)) (lf 3293455)) (node (node (lf 963870386419851398) (lf 8265096202707324796972) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 1130494776001740822) (lf 1564735) (lf 1564735)) (node (lf 122609909481630) (lf 1044917583901622294) (lf 122609909481630) (lf 122609909481630)) (lf 3318163)) (node (node (lf 14966841503) (lf 128654940913764) (lf 14966841503) (lf 14966841503)) (node (lf 7047094341) (lf 855777395541000234) (lf 7047094341) (lf 7047094341)) (node (lf 129207851638955) (lf 1044949469739221024) (lf 129207851638955) (lf 129207851638955)) (lf 11275124747))) (node (node (node (lf 1122439) (lf 837769596718497820) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1053954470105088076) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 7969669054559328321544) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007221) (lf 8560262142076933308496) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 136353804517462) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1130480481410842632) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 7674512144379207122956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309863)) (node (node (lf 5972959241) (lf 1080958476085919788) (lf 5972959241) (lf 5972959241)) (node (lf 499745) (lf 1130500273828397082) (lf 499745) (lf 499745)) (node (lf 123709823844560) (lf 7674737329858134196246) (lf 123709823844560) (lf 123709823844560)) (lf 3441003)) (node (node (lf 12013838499) (lf 136351925583930) (lf 12013838499) (lf 12013838499)) (node (lf 7181262915) (lf 1130522265537675312) (lf 7181262915) (lf 7181262915)) (node (lf 7584211047) (lf 7674728331454972461094) (lf 7584211047) (lf 7584211047)) (lf 112162400985164))) (node (node (node (lf 352267) (lf 1008892085283848220) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1080980466318475348) (lf 130304007577741) (lf 130304007577741)) (node (lf 712787) (lf 6272640657369000624136) (lf 712787) (lf 712787)) (lf 2056379)) (node (node (lf 10134659219) (lf 100067639132204) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1130534357481406472) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570708) (lf 855760899175350284) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408193)) (node (node (lf 1286173) (lf 954865387664212026) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 108859503460384) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7305766421785276301338) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 774711505958748292) (lf 1053959972763549782) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12248998395249496195084) (lf 1130525565414785092) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129454063665) (lf 7674728336952530599984) (lf 62129454063665) (lf 62129454063665)) (lf 1053944574500093959)))) (node (node (node (node (lf 1204363) (lf 131950724382822) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 8265096210403906191418) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898083468) (lf 1130534362850115672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 8560226103384309628990) (lf 958547) (lf 958547))) (node (node (lf 6346382602072256233604) (lf 117659825143894) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1117024663345430614) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 7969876220142187741192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293443)) (node (node (lf 954862087519248530) (lf 837764095402262572) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 102816351084699) (lf 1130494775867523092) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 999880487445200916) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 6375612447) (lf 136353670398036) (lf 6375612447) (lf 6375612447)) (node (lf 963883583311200390) (lf 1130496976098770982) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098570) (lf 891820483057057824) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102263909990407))) (node (node (node (lf 13221568645) (lf 8855211860285916020764) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 8634031101774372962380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 7231790284410349322248) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 8560199086184591867974) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 954875282463555660) (lf 1695883) (lf 1695883)) (node (lf 97318390276241) (lf 1080992560946430054) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441649815) (lf 8781650052977196253192) (lf 119311441649815) (lf 119311441649815)) (lf 3195163)) (node (node (lf 2214780937) (lf 8855392013067104190508) (lf 2214780937) (lf 2214780937)) (node (lf 860289795624386718) (lf 1130511268676403222) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 7010555464011580047382) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 6509830173) (lf 131953475846246) (lf 6509830173) (lf 6509830173)) (node (lf 7046995977) (lf 1130514568553513002) (lf 7046995977) (lf 7046995977)) (node (lf 9224435015574619766954) (lf 1044957166320730144) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 16644374667))) (node (node (node (lf 1122313) (lf 136351656935452) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 136353132888140) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 693629111553441800) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798679) (lf 8781650096957661364312) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1080987067146436704) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 1130493675550572552) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 8781316788803793485836) (lf 5973401685) (lf 5973401685)) (lf 3244331)) (node (node (lf 2080612379) (lf 136350985404460) (lf 2080612379) (lf 2080612379)) (node (lf 5033730115) (lf 1130514567479771162) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 7674755344256643710998) (lf 7181492323) (lf 7181492323)) (lf 3244399)) (node (node (lf 12013887651) (lf 112162400665676) (lf 12013887651) (lf 12013887651)) (node (lf 129206509461699) (lf 1130512370872401982) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 8781559997477323096102) (lf 132507192090831) (lf 132507192090831)) (lf 12214919268))) (node (node (node (lf 1400971) (lf 1080949679992913948) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 136353669759060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 7453232278088559411208) (lf 14430134467) (lf 14430134467)) (lf 2007261)) (node (node (lf 10403111059) (lf 963869287847215148) (lf 10403111059) (lf 10403111059)) (node (lf 1107986125593821334) (lf 1130488178260787212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354476007638) (lf 7969732107153134878732) (lf 136354476007638) (lf 136354476007638)) (lf 3211591)) (node (node (lf 33537051025429) (lf 1053944579466543162) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042086981) (lf 138002668584992) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1071946878649925664) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3449251)) (node (node (lf 1324083581831888902) (lf 136354475720800) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 121510062301387) (lf 1130517868967493702) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792259289136) (lf 8781623053369664536624) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 112157031759883))))) (node (node (node (node (node (lf 286739) (lf 117654589980683) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 128655075131494) (lf 100616656707747) (lf 100616656707747)) (node (lf 112713566560397) (lf 1130534361642156102) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 7969876249829001691198) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 42334217805837) (lf 837764099965665324) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1008923971121053782) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 7674638242969750470664) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7449862207)) (node (node (lf 1220629) (lf 1080962878159061036) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 1130500272888872972) (lf 34638710399003) (lf 34638710399003)) (node (lf 190221820510282) (lf 8781505939988143390732) (lf 190221820510282) (lf 190221820510282)) (lf 3457353)) (node (node (lf 121506572230805) (lf 112162266447948) (lf 121506572230805) (lf 121506572230805)) (node (lf 112163408068740) (lf 130849736343584) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274597) (lf 855780690384781344) (lf 7047274597) (lf 7047274597)) (lf 3416479))) (node (node (node (lf 1597603) (lf 136355146457194) (lf 1597603) (lf 1597603)) (node (lf 128104984289417) (lf 8855446063959214129210) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 7674737355146901635140) (lf 679987) (lf 679987))) (node (node (lf 139271) (lf 16644473000) (lf 139271) (lf 139271)) (node (lf 12819226791) (lf 1053965465221382240) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 7969885227341442498568) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 5838659603) (lf 7822338316140471222316) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1130514567077117972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 747680004065984534) (lf 778319) (lf 778319)) (lf 3424599)) (node (node (lf 6375596055) (lf 136353804615766) (lf 6375596055) (lf 6375596055)) (node (lf 5973352519) (lf 1130514568285077542) (lf 5973352519) (lf 5973352519)) (node (lf 131407546245323) (lf 1044942872669356064) (lf 131407546245323) (lf 131407546245323)) (lf 12215189639))) (node (node (node (lf 13221666949) (lf 954862087518715932) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 8634040108973627719756) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 675614713043927048) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8191327255104513048646) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 116559507652692) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328744) (lf 137999045009434) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068439) (lf 6124985642184786214924) (lf 135804653068439) (lf 135804653068439)) (lf 3522845)) (node (node (lf 729111) (lf 8855401020266358947884) (lf 729111) (lf 729111)) (node (lf 860289795624386718) (lf 1130525562327777302) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401054597152) (lf 8191210135125922136086) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506533)) (node (node (lf 2617548835) (lf 918836590779400250) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098593296452) (lf 1071950177655177258) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175177933) (lf 7231979450987862016036) (lf 16175177933) (lf 16175177933)) (lf 136350985674796))) (node (node (node (lf 756683911430455428) (lf 8855274910680699322396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672459788) (lf 8634040113371674230868) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1008921229322190992) (lf 882780298318970888) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905775456473)) (node (node (lf 14026940557) (lf 16644374628) (lf 14026940557) (lf 14026940557)) (node (lf 134152566751380) (lf 1130511267736879112) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288981) (lf 7453160222693544607756) (lf 6510288981) (lf 6510288981)) (lf 3457325)) (node (node (lf 102815008792731) (lf 117659959459926) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 1130534358689366042) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 8560289131788860375062) (lf 57731139018789) (lf 57731139018789)) (lf 3408241)) (node (node (lf 95119098552483) (lf 1008922876978135124) (lf 95119098552483) (lf 95119098552483)) (node (lf 1053955576127045770) (lf 1130531062570352702) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913600174) (lf 7969849217236121141290) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 131953610252400)))) (node (node (node (node (lf 1138821) (lf 6845923339) (lf 1138821) (lf 1138821)) (node (lf 819747502366670982) (lf 136355146809450) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306155323533) (lf 1130525565817438282) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 7674737351848366751806) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 95118293082253) (lf 94569275113516) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 117654590095446) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486509076) (lf 7674701293364533772296) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 210014103650366)) (node (node (lf 117110136283283) (lf 954863188104085548) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 1130514566540247052) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297153620230170) (lf 7010456383720266088468) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3440973)) (node (node (lf 120956816408716) (lf 136353133527116) (lf 120956816408716) (lf 120956816408716)) (node (lf 6912925767) (lf 1130500274499485732) (lf 6912925767) (lf 6912925767)) (node (lf 16644964585) (lf 882809985133166624) (lf 16644964585) (lf 16644964585)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 100066833694748) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957384) (lf 1053944574500454458) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989319) (lf 7231754255613330292744) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 7969930296323065118788) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 123157517500512) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1117021365481586784) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 7674755336560062316552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 819742003734659206) (lf 8633995055385167888428) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499757) (lf 1130488178931875862) (lf 499757) (lf 499757)) (node (lf 123160269340830) (lf 936831191234117654) (lf 123160269340830) (lf 123160269340830)) (lf 3440987)) (node (node (lf 14966579355) (lf 1080987067951743072) (lf 14966579355) (lf 14966579355)) (node (lf 5973270537) (lf 1130531060959739942) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962059) (lf 1044943972181000224) (lf 131407411962059) (lf 131407411962059)) (lf 11275395172))) (node (node (node (lf 188423) (lf 1053941279321047068) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 8634085144969901506636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965261) (lf 7231799291609604079624) (lf 7583965261) (lf 7583965261)) (node (lf 958549) (lf 8781650087062056714310) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 136353670299732) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 138001997799494) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 7231790286609372577804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 5972860937) (lf 8634085127377715462188) (lf 5972860937) (lf 5972860937)) (node (lf 516129) (lf 1130493676758532122) (lf 516129) (lf 516129)) (node (lf 123709958095064) (lf 7453367393773962166294) (lf 123709958095064) (lf 123709958095064)) (lf 3457383)) (node (node (lf 6644129827) (lf 102266796015674) (lf 6644129827) (lf 6644129827)) (node (lf 5167996995) (lf 1130512369932877872) (lf 5167996995) (lf 5167996995)) (node (lf 1957999) (lf 8191210143922015158310) (lf 1957999) (lf 1957999)) (lf 16644472967))) (node (node (node (lf 1138699) (lf 1117004868243521564) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8634085149367948017748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 999873890375434248) (lf 1728595) (lf 1728595)) (lf 1121531563521933528)) (node (node (lf 936845489248239752) (lf 1080992564704575594) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 100617327796375) (lf 1130522262853320712) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 7231817308207136849932) (lf 136903762043093) (lf 136903762043093)) (lf 3359035)) (node (node (lf 837756402579759242) (lf 128655075737706) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14161633475) (lf 138000520839200) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219358924836) (lf 891797393312579610) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3506545)) (node (node (lf 95119098552453) (lf 1080980471016194132) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336231399437) (lf 1130517868833275972) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 7231979457584931782704) (lf 62129856913489) (lf 62129856913489)) (lf 1008908580441292858)))) (node (node (node (node (lf 1204359) (lf 128649974824971) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 8633995063081749282874) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707800064226900869260) (lf 1130531063778312272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367650955440) (lf 8560199081786545356862) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 112710479093893) (lf 12215287976) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 136353803976790) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 7305793433487435923464) (lf 121510599237781) (lf 121510599237781)) (lf 3227907)) (node (node (lf 117110136283269) (lf 7527109346167288709164) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584825526706189451290) (lf 1130485979774369812) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832804045) (lf 882786895388737556) (lf 14832804045) (lf 14832804045)) (lf 3178833)) (node (node (lf 2214846491) (lf 116560312975444) (lf 2214846491) (lf 2214846491)) (node (lf 113263053914246) (lf 1130517866685792292) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076801099) (lf 999903577189629984) (lf 61030076801099) (lf 61030076801099)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 6862963500321660567580) (lf 9463472261) (lf 9463472261)) (node (lf 58827831861283) (lf 1117021362931449914) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 5682263782215928414216) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 8560262135479863541828) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 16644489384) (lf 1695889) (lf 1695889)) (node (lf 97318524526761) (lf 16643833956) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804653084887) (lf 8191327221019652587528) (lf 135804653084887) (lf 135804653084887)) (lf 3227927)) (node (node (lf 2214780949) (lf 954857685714108460) (lf 2214780949) (lf 2214780949)) (node (lf 516155) (lf 1130496975025029142) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 6272631657866327261206) (lf 1843297) (lf 1843297)) (lf 3375457)) (node (node (lf 999903581552459926) (lf 131953475846244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5436383241) (lf 1130507971483648042) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234498250) (lf 1071971067906097184) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 11275427942))) (node (node (node (lf 1237127) (lf 918834390011314204) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 136353132871756) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573325) (lf 8191029983444245594120) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 8781623070961850581072) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 123156577419360) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 1130485978969063432) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 729121) (lf 136350985388076) (lf 729121) (lf 729121)) (node (lf 401441) (lf 1130507970409906202) (lf 401441) (lf 401441)) (node (lf 1859683) (lf 7969885235038023893014) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 15235063971) (lf 954875283403079756) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1130525564072607792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 7453376409769309945894) (lf 7449960551) (lf 7449960551)) (lf 116560447463508))) (node (node (node (lf 614411) (lf 1117015863359963164) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 136353669742676) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 7010510420318724866056) (lf 14430150867) (lf 14430150867)) (lf 25502318652)) (node (node (lf 10403094675) (lf 837768498280611884) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 1103463281961631756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159866687700) (lf 882782497342226444) (lf 123159866687700) (lf 123159866687700)) (lf 3522881)) (node (node (lf 18143888236565) (lf 1008908583192756282) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704884293) (lf 138001997414432) (lf 5704884293) (lf 5704884293)) (node (lf 65428391780423) (lf 8191327230915257237530) (lf 65428391780423) (lf 65428391780423)) (lf 3424627)) (node (node (lf 810740302977712260) (lf 1080981570527821910) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1495239061920104460) (lf 1130531062973005892) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792662138960) (lf 7674737344151785357360) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1053944574500093963)))) (node (node (node (node (lf 1335435) (lf 16644104294) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 954865382295502906) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1130531064717836382) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 8781587032269226901566) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 123157383282784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 123152148234336) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 8191237149027105013768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 837764095536480300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998078634) (lf 1130496974890811412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338135) (lf 7231979442191768993812) (lf 6510338135) (lf 6510338135)) (lf 3473749)) (node (node (lf 2080595991) (lf 1008923976355545174) (lf 2080595991) (lf 2080595991)) (node (lf 5436399685) (lf 1130500274633703462) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545429098538) (lf 909834881834975264) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9060532235))) (node (node (node (lf 10000375941) (lf 1116987276057215004) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8855392030659290234956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 7305577260705321746440) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 8781560015069509140550) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 963882481718313036) (lf 1302663) (lf 1302663)) (node (lf 132503030833321) (lf 136355146186854) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415255) (lf 5534689831825006821388) (lf 135804250415255) (lf 135804250415255)) (lf 3244315)) (node (node (lf 270359) (lf 1117009267363840044) (lf 270359) (lf 270359)) (node (lf 105015844192430) (lf 1130512368188047382) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332287299617) (lf 8781442895090918227990) (lf 53332287299617) (lf 53332287299617)) (lf 3375461)) (node (node (lf 6509830173) (lf 16644472934) (lf 6509830173) (lf 6509830173)) (node (lf 7047159889) (lf 1130517867088445482) (lf 7047159889) (lf 7047159889)) (node (lf 9224444022773874507946) (lf 1071978764487606304) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 98967590363180))) (node (node (node (lf 139273) (lf 7527109337371195686940) (lf 139273) (lf 139273)) (node (lf 33538393350181) (lf 1117021364139409484) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 6125012661583527231496) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130775) (lf 8781695132953935151192) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 136354475606112) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 1130494775062216712) (lf 12550824099) (lf 12550824099)) (node (lf 6510288983) (lf 6051207673089068548108) (lf 6510288983) (lf 6510288983)) (lf 3260715)) (node (node (lf 1946378259) (lf 8855491092258906521644) (lf 1946378259) (lf 1946378259)) (node (lf 5033746499) (lf 1130517866014703642) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 8191291199919214952470) (lf 15772442819) (lf 15772442819)) (lf 3285391)) (node (node (lf 15235113123) (lf 112162400682060) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1130514569895690302) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192090799) (lf 8191291208715307974694) (lf 132507192090799) (lf 132507192090799)) (lf 12214919270))) (node (node (node (lf 1663115) (lf 136349911662620) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 8855491114249139077204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 7674593206973476683784) (lf 14430134419) (lf 14430134419)) (lf 1941725)) (node (node (lf 12013723795) (lf 1008905284121002028) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 137998104789004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354476007636) (lf 7969759128750899150860) (lf 136354476007636) (lf 136354476007636)) (lf 3227975)) (node (node (lf 18143888187405) (lf 1080966177230815290) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 138003205521440) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 765703198936973344) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 12214648932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323595) (lf 1130522267014070342) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192107241) (lf 8781650074967428808752) (lf 132507192107241) (lf 132507192107241)) (lf 112159515000908))))) (node (node (node (node (node (lf 548899) (lf 136353804247126) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 131953610063974) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 1130517869235929162) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057856721) (lf 8191237178713918963774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 80999653353768227677749252) (lf 918828893258481708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 8634085150467459645526) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 8781442887394336833544) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 210014640652382)) (node (node (lf 5704491029) (lf 136351522848812) (lf 5704491029) (lf 5704491029)) (node (lf 33539064422427) (lf 1130507969470382092) (lf 33539064422427) (lf 33539064422427)) (node (lf 190221820510234) (lf 7969903243938975268876) (lf 190221820510234) (lf 190221820510234)) (lf 3195211)) (node (node (lf 121506572181645) (lf 112162266464332) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 138004682096672) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584161895) (lf 936845484885409824) (lf 7584161895) (lf 7584161895)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 136355549077616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792726454291169416) (lf 1117015865373229114) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (node (lf 13651122103079349665842) (lf 7969885260326791331908) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647199) (lf 102266796572730) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 1080987063388258400) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 8191246156226359771144) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 7896125292435443646508) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499771) (lf 1130517865612050452) (lf 499771) (lf 499771)) (node (lf 123710025162959) (lf 855766396733489174) (lf 123710025162959) (lf 123710025162959)) (lf 3490135)) (node (node (lf 6375858207) (lf 123157382725728) (lf 6375858207) (lf 6375858207)) (node (lf 7047094343) (lf 1130517866820010022) (lf 7047094343) (lf 7047094343)) (node (lf 131407546245291) (lf 1071964470836232224) (lf 131407546245291) (lf 131407546245291)) (lf 12215189643))) (node (node (node (lf 13221798021) (lf 1008905283047260188) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8855401037858544992332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 6124994647185017716744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056518695862450) (lf 8560262136579375169606) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 116559507669076) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 137999716098084) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804116066455) (lf 6272559594774731063308) (lf 135804116066455) (lf 135804116066455)) (lf 3178789)) (node (node (lf 2214764553) (lf 1117010366875484204) (lf 2214764553) (lf 2214764553)) (node (lf 516157) (lf 1130531059885998102) (lf 516157) (lf 516157)) (node (lf 123710025179345) (lf 8560145016600784257046) (lf 123710025179345) (lf 123710025179345)) (lf 3359079)) (node (node (lf 2885984291) (lf 954865387798429754) (lf 2885984291) (lf 2885984291)) (node (lf 12101532535098593296392) (lf 1130534359763107882) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16175177901) (lf 8781505953182282924068) (lf 16175177901) (lf 16175177901)) (lf 12080734308))) (node (node (node (lf 92368171745412) (lf 1116994972638724124) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318390292645) (lf 8855401042256591503444) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360118928) (lf 891787497707929608) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1121531563521933528)) (node (node (lf 11879456905) (lf 128654135607398) (lf 11879456905) (lf 11879456905)) (node (lf 1098977826827436180) (lf 1130512367248523272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729173) (lf 7674521151578461880332) (lf 729173) (lf 729173)) (lf 3522861)) (node (node (lf 102814874558611) (lf 123157517598816) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 137999715434528) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219359170628) (lf 8781695096670051434518) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3441009)) (node (node (lf 99517145063587) (lf 116560447176788) (lf 99517145063587) (lf 99517145063587)) (node (lf 1679437) (lf 1130534361105285182) (lf 1679437) (lf 1679437)) (node (lf 131957436039342) (lf 8560145027595900534826) (lf 131957436039342) (lf 131957436039342)) (lf 131953610285168)))) (node (node (node (node (lf 1204357) (lf 9328967780) (lf 1204357) (lf 1204357)) (node (lf 819750800968704134) (lf 136355549462640) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 130305886822541) (lf 1130531063375659082) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919587536) (lf 8191246185913173721150) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 112710479126669) (lf 1053936882079842348) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1053959967663226966) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 7969849198544423469064) (lf 119311307530389) (lf 119311307530389)) (lf 3187075)) (node (node (lf 99516339626117) (lf 963870387358842924) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455804051498) (lf 1130517865075179532) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305045) (lf 7231817312605183361044) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 990878240020267148) (lf 963886880570130516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 1130507971080994852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16108036264) (lf 891817184522125344) (lf 16108036264) (lf 16108036264)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 1008898685977493532) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915941000) (lf 1080966172667330618) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731143) (lf 7453115184498247565320) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 8191291225207982391364) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 12215189604) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 1117024664016519264) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 7969930263337716285448) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 963857191810515078) (lf 1117004869317263404) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499741) (lf 137998775877654) (lf 499741) (lf 499741)) (node (lf 123160269275294) (lf 972859988789952534) (lf 123160269275294) (lf 123160269275294)) (lf 3473755)) (node (node (lf 12819095703) (lf 136354475704416) (lf 12819095703) (lf 12819095703)) (node (lf 7047012361) (lf 1130534359494672422) (lf 7047012361) (lf 7047012361)) (node (lf 131407411962027) (lf 1071965570347876384) (lf 131407411962027) (lf 131407411962027)) (lf 11275427940))) (node (node (node (lf 319495) (lf 1080962877085319196) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 1117015866581188684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 7305586267904576503816) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 8781695125257353756746) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 1008923975550238806) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 138002266234954) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 7305577262904345001996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943)) (node (node (lf 729109) (lf 8855446056262632734764) (lf 729109) (lf 729109)) (node (lf 4228259873) (lf 1130494776270176282) (lf 4228259873) (lf 4228259873)) (node (lf 123709958095056) (lf 7674728322658879438870) (lf 123709958095056) (lf 123709958095056)) (lf 3359083)) (node (node (lf 11208532131) (lf 102266796032058) (lf 11208532131) (lf 11208532131)) (node (lf 7181279307) (lf 1130514568956166192) (lf 7181279307) (lf 7181279307)) (node (lf 62129856929895) (lf 8560145025396877279270) (lf 62129856929895) (lf 62129856929895)) (lf 102266795671559))) (node (node (node (lf 106507) (lf 954848889621086236) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 1117015867118059604) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1044909887320227848) (lf 5839167571) (lf 5839167571)) (lf 136905574121688)) (node (node (lf 1204243) (lf 136355146694762) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 1130525561388253192) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 7305604284502109274124) (lf 136904298930391) (lf 136904298930391)) (lf 3522875)) (node (node (lf 837755303000948874) (lf 131953610621040) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235375299) (lf 138001460477984) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7010510430214329516058) (lf 61029942616135) (lf 61029942616135)) (lf 3539313)) (node (node (lf 99517145063557) (lf 136353670414420) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 1103500669115629636) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 7969849220534656024624) (lf 62129856913457) (lf 62129856913457)) (lf 102261426962443)))) (node (node (node (node (lf 1335431) (lf 128652189450342) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 1117004870256787514) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 1130534362313244752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085497268139327664) (lf 7969930293024530235454) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 112711552835717) (lf 102266662355002) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 8855491115348650704982) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 7453367386077380771848) (lf 119311307415701) (lf 119311307415701)) (lf 3252619)) (node (node (lf 810733704834072708) (lf 7822257251347178405932) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911276715) (lf 1130488178797658132) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 891794094777696276) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 2214846487) (lf 1053958873117704276) (lf 2214846487) (lf 2214846487)) (node (lf 117661100425350) (lf 1130525563267301412) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076604459) (lf 1044939574134423584) (lf 61030076604459) (lf 61030076604459)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 774704904525938716) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1117024661466382394) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 666607513789169672) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 8781650085962545086532) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 102265856507962) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 136355146186852) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 8560262102494514708488) (lf 122610110881943) (lf 122610110881943)) (lf 3277079)) (node (node (lf 1543675913) (lf 954857685848326188) (lf 1543675913) (lf 1543675913)) (node (lf 105015911309487) (lf 1130500273559961622) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018385) (lf 6493992586751244533782) (lf 53332690018385) (lf 53332690018385)) (lf 3408225)) (node (node (lf 53328528793629) (lf 16644472932) (lf 53328528793629) (lf 53328528793629)) (node (lf 7047159877) (lf 1130511270018580522) (lf 7047159877) (lf 7047159877)) (node (lf 9224444023324234498218) (lf 999917870841004064) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 128654135844970))) (node (node (node (lf 1368199) (lf 100066027946012) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1053954470105104460) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 8559964864919107715080) (lf 132505178595533) (lf 132505178595533)) (node (lf 974951) (lf 8781650092559614853200) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 123156577435744) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 1130488177992351752) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 8191020978444014092300) (lf 53332287348821) (lf 53332287348821)) (lf 3162411)) (node (node (lf 729097) (lf 1053936877919060012) (lf 729097) (lf 729097)) (node (lf 1441185969645944864) (lf 1130511268944838682) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 6913040483) (lf 8191246163922941165590) (lf 6913040483) (lf 6913040483)) (lf 3506539)) (node (node (lf 11476983971) (lf 963882482657837132) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 1130534360165761072) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960527) (lf 7674737338654227218470) (lf 7449960527) (lf 7449960527)) (lf 117659959091286))) (node (node (node (lf 1155211) (lf 136349911646236) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1053958868151615572) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 7231871349203642138632) (lf 14295916739) (lf 14295916739)) (lf 2056429)) (node (node (lf 12013707411) (lf 918833291573428268) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 1130484879725854732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 891789696731185164) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3547567)) (node (node (lf 18143888236557) (lf 102266661797946) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778626117) (lf 138002265882656) (lf 6778626117) (lf 6778626117)) (node (lf 65428391780391) (lf 747687700647411744) (lf 65428391780391) (lf 65428391780391)) (lf 3506547)) (node (node (lf 810742502000967812) (lf 123157516943456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495237412451287052) (lf 1130534361507938372) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138928) (lf 7969930285327948841008) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1053944576715079738)))) (node (node (node (node (lf 1597579) (lf 16643833867) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 1117009268303364154) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465227) (lf 1130534363252768862) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 8191327250706466537534) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 12080971876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1053965465221365856) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 8560172030501967134728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 8633913990591875072044) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078618) (lf 1130500273425743892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 7305793440084505690132) (lf 794719) (lf 794719)) (lf 3490133)) (node (node (lf 4228112411) (lf 117659824586838) (lf 4228112411) (lf 4228112411)) (node (lf 5973270597) (lf 1130507971215212582) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545428901930) (lf 936856480001851424) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85768752300043))) (node (node (node (lf 11074117765) (lf 100067639001116) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 1117009269511323724) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 7674512142180183867400) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 7969930297422576746566) (lf 2056371) (lf 2056371))) (node (node (lf 1433735) (lf 112161461141580) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 136355548889190) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 5682263784414951669772) (lf 122609976631495) (lf 122609976631495)) (lf 3277083)) (node (node (lf 5972959255) (lf 8265105209906579554348) (lf 5972959255) (lf 5972959255)) (node (lf 105015844192414) (lf 1130514567211335702) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401457315920) (lf 7231979443291280621590) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391845)) (node (node (lf 270353) (lf 1080992565509881962) (lf 270353) (lf 270353)) (node (lf 5973352457) (lf 1130522265135022122) (lf 5973352457) (lf 5973352457)) (node (lf 16175177963) (lf 1071984262045827104) (lf 16175177963) (lf 16175177963)) (lf 94564845453323))) (node (node (node (lf 92918464454789) (lf 7822257242551085383708) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 1117024662674341964) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 747672307484590088) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130743) (lf 8781695136252470034526) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 11275124836) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1130496974085505032) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 6272568601973985820684) (lf 6510288983) (lf 6510288983)) (lf 3309867)) (node (node (lf 3959660571) (lf 1117021361991925804) (lf 3959660571) (lf 3959660571)) (node (lf 13356277955) (lf 1130522264061280282) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 8560226081394077073430) (lf 15772442787) (lf 15772442787)) (lf 3309935)) (node (node (lf 1351717) (lf 1053954475205410892) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 1130517868430622782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957436268750) (lf 8560289140584953397286) (lf 131957436268750) (lf 131957436268750)) (lf 12214648843))) (node (node (node (lf 1155085) (lf 1117024659453116444) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 1117021364676280404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 963886882651390098) (lf 8781397851398063046664) (lf 963886882651390098) (lf 963886882651390098)) (lf 137455329968348)) (node (node (lf 14161207443) (lf 98967590043692) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1130493675819008012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376022091) (lf 7969786150348663422988) (lf 6376022091) (lf 6376022091)) (lf 3293511)) (node (node (lf 10478020867438799962132) (lf 136351925567546) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 117111747289221) (lf 138003608223776) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214755541699262988326) (lf 882796790993436704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)) (node (node (lf 1324114368627269638) (lf 128655075131492) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912724082829) (lf 999907976779907142) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107217) (lf 7305793463174249873470) (lf 132507192107217) (lf 132507192107217)) (lf 136353133191244))))))
set_option maxRecDepth 524288 in
private def p31123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa94052819306812d1e33889590baa2572052cf1b1ef23dcc0528b468f8719c43e185d50f812d1e1528673067a0d0417781b31e3a0a3c0398f7504ae03447b48f6b0862013405586ab0d1e1ba415985ef06aa2d1c10e8f709ef73aec6004f79814a3d24799867316d60cf4177813d16693dce15280570ce63c7419e834105de02c47b58139027a2c647b98f709eef2d6475d8b5a9eeb2bf409e8af88dd71dfc3754f73806e018278ec67316da0cf41778f1c814b02941528f63035e3dbc10a8f73165e0d5459b4f73827a3dc60a08ad89edf073c7b6c05704153dae1aa8b2e9ed30d545bf4b47968e04f45c14f678d6a3d963bc86ae9ec70a947a74f6182822b827afc597167d3d76038807316a13d6e06f80d715d502961528673014a0d027accb3702722c7a7abc70707a902960d780a5166204f45b340a5835e02945b68f1d827a2cda052cf1b054a01dc78e8f59038e06ac0d781b3032603141298f5b00ee19c405280db01be3d5c5bd8f2d16ed3d6e14780730ce20d545a58b2f16fe03c402684311eae02ac5bb86af1d761a5c5ba86b50952049a7acc1af166a04f45b546bf8eba1afa7abc28f00e610ac2cb82390db21a4c35680ab01b62d2c2808b7e9e7319cc11985d5116d223e338888f0baa223278ec6730ce2075c1274f1b8ce60cf479c8f1a8067071c039840b07fe2fdc608803306b6002278dcf1d1e353d5605586af1e971a5c3678f169e373c6c5eb86731e9606bc7a8c33f06793d2e14d8f4e9e373d445cc8baf038a3d2c03b8f1b0cee19cc33882ad04f20a8412780211e7a2d940388f551ea6036c5c34f558ce60a843388f4b00ee093c00b8f47083a3c3406481b3183d3d4e142804f1e553d465c38f4b1e3609c41aa8bd69e9f19cc1a04f4d80a601827a5cf1b0cee3d2c03d8f4c9e973c6c33b8f4b1e9b09f478d8f49170e05240a88b2b15e6010c7474f4b9e363d2414d86730ce2093c01080251e7a2d941a080c503660f9460f850118213d2633b86730ce209ec13f807b054207441274f478ce63bfe0588efe9e6f19c475d840507fe30145fb839d182d3cc635d8f238efe1ab278dcb871e3606bc79b4f1b9e662f1c79f8f2305de2ebc14581c9009e2e1c78d8f0900e605240aa8b2b183603cc09784b7183e3c347a38f311e5702ac79586b29e8f19cc77f4f31970e3c2406780d51e613d1601a80649e8719cc7a0c07902d93c46788817700ee2c4a79fc67306793c2631f863300aa015c17d8f089e7b06ac77c4f3b81e604b279ccb8705de3cde09e8b489e6b1e443b84f338ce619c478fc07b1e3d3cc65898af31e5f00d40314f2d87fe0f82752c07d1d493cae0fd869d8d3a1b4a794c4330a9d3c9e15282fa9e4b1e4c3a8c7850ea13c8e5a4813d170d3c8636980ab0d3a1aca78ac6731e293c7e150824a9e3b2e1c78dc1930ce606540cb8b6516923c6603c8f149e2f07240fd4f1581f605c2789c0ab0dd21df43554f1182e605d40bb8b2b16263c3e01e809a9e1b19c421684291e17301475d8c109e1319cc05e80bf06893c1e0e782089e0b014c0334f0380ae0a940e7820a9e031e5c3b4c5f70d431a843b44eff81660d0277ec03b1d093bee07080649df319cc77bc07902e13bd631e8633072a0e5c22084cc867f18fc31982fa867b0cfc061833c9de719cc33882a90bd203141a0466b8ca213b43354ef18ca219fa0bfc15f02fd1e0e32987828d471a8c777c7810ce93bb62c582c29daf196c1c684aa8f070b3c17245438cea150c76b87829dd7197c7694ee983823b9e2a08ee58e6e1a7e34f87830ce93b8e76c85409dc307042a04edf83aa009a76ec64f08ea13b4089849c9db714fc76cc7191daf1e1439b4ed589ba0e347244ed38c9e19aa3bac7750c4d1b06360871b8ef61c6a768c7170e531e443944ecf89563b3638b87218f221c82765c673063e0c8416e82489d93008401185609d8b14647624ec783ba0a8c1244ec5811e0632761c2a1048d11ae14f824888c7118c05a846a9d83193426c846f09093afe022838883a7074c0e883229d7b0c7c191807b03a20a8412444bf898612fc08144d186ce134275dc07d08760d9c1f24eb98ca60b8a75bca5514be160c52d4eb59d6a32bc1d38ca49d6b3ac465983ab19453ace15986cb0efa1ba2191c67306453ac61de83a519513abe02c83949d5b0b441714eab817603040134ea98c9615b4753c6750e821dec3c341d583a60754323439380b210ec1c94ea5887a0f92751c60f0c2e0a7422280c89d43144420b4e9f8c6a19042664e9d883e114a74dc51f0a853a6602980629d2f03cc08c4e958a22106a749c5c90cfd19be327866e9d2310dc2344e8f80a6039c10f80649d1b0a742f344d180fa10ec1ee44cb89a218dc2654e8b886e11a4058852e9d132ba42808aee9cff01f41b08e7e8a5b10d402c835f072914ae29680c50a553a1e21a84689d0b014c07480649d07014c21a83949d03014c07480629cff0fe421983dc9cfb10d41c94e7b8a3219fa73cc3cf0a0a39de33a87291ceb1e443c04e7383ae091a39fc7850e7d39c613086750dca1dac3c4462f8c7a18bc2e48e6f8a2219fa736c3cf0a1539ae3c8878e9cd30cb449d483b865a20ea710c47708f2009a707c2af0bf537367108e0f0af23732733c1d7053e0842732c51d08e61412731c2af04c139862268451149d) (ReplayFast.packedGroup 6 0x15d60e4804f1e690c1e78d875b035e06dc19f80a5066615dc2808bab0d962e8c2ba8ac90b2e19dc33986711ee20954183891f04f207ac4bd46d78d561b5c11c823b038e05845c480ab0446035c56e45779e361d6c0d78f1d1eba06dc19f83330aee15e42808f5704aa3dc456686cb15a11dc631386751cea1dc27b8c68b0f1f19d473a878e9ed739ac39e4f6597f61b2c6094f578392013c2cb8f3585122d1e11c86938db21a4c3668f169297189c79a873c90273a9c2b447878f0e19d23adc1af1e3a06dc78d80a50ce22e6c5a8857917723aec36587c3177508d601f809a836f06bc78e80a50ce206dc75d82350eb62d445dd81af0d961f0e2808bc08eb719cc338835b80f60a841258f891e92015401a8f98846b06bc0db86cb1e3a3c6c19f8289014a08d415885970eb62d3c1ad8baa8eb701cc02781c91e2a08e436686978efe1b621adcf1b014a0cfc0db8501056301cc0d786cb0ce23aec78e805516b62e9460681a1039210c47a980cb01ae03445748f2f161908d603986cb0ce23aec78e828904a2094c12b82350be20ac41ad8b5b174a30340d0804f1e2a10c4790440b9eca1b3a1adc42b0b2e0d6c205804f0f85102e215859706b601cc20586970d9e252a205c6af015606840cd8b4a86b701cc5888b971756304c03b803f009e039404f8f1507ce102c3668bf30d260d6c7ab42358d963c7414482350856165c2ec875b0d2e1b3c4098bab14af013c78a48138ce2204c4a5cf150f8714045a7423580e61b2c3388ebb1e3a0a245ad8ba5181a013c78a843103421b3c34b86af0156037c11a8c068d9711047b842358ce23aec78e8b5b051210d47b88c0d086206843e180aa836f3c6c19f8289014a19dc7b581b700ee08d4128825304aa0abc36586110c2616040728f2d1296165c5fc8b93007e088c04f8ae908160e8c5f5494b9f1e01cc7be86710bb22ac43ac875b0d261a5c38386cf1e2a2e8c5d2835d07aa0ddc75446cb8ce619c47b98aba846b06dc7b58073014a3df40d78f1d1e360cfc1448677046a2d3c0e48f150d961b3434786930dd21b6411c859716b63cb43098b5d01be17c47c142358cee3dac118823504f2077c0db8073014a3df478d833f0512252c3098a57168e3e142f88ba703923c5436686930db2174411c4f8580ee19c443d809907c2031c7c24b4780e619cc6038f8f174a037c2f881c91ea60584517494b8cee3dac118823504f2077c0db8073014a3df40d78f1d1e360cfc14480e51e5a2d1c52b8ba503923c5436686930db208e42e8887b1f2a252a52bc6730ce2165c5168abb15620c1c0af85ef1d5221e41bb809914ad2d1e33b823104f20a2433885eb0c22162c111894b0b2e2af24a5cba515d23c5406b8eb2846b06dc7b58073014a06bc78e833f1e3619dc3398671123a255c5a382350b2e175c3098f2d174a2d6c0b08f530f87036c5bb41b79ed601cc0528f7d035e3c7478d833f051219e433b86730ce23d240c68f9d1f46095c068891d12ae3e145a38839046a031c309815f0f862d3c5a5894b036e3d4a7d1c07316022bec57e8f1501b6065479047c38ce619c43e1891d12ae2d1c41c859708b6057c1f08b5a9f3b19c420e8425086210bc7c78b0b17f6300403e83e104ae14bc22d8b478ce2255c2e88b469ed702947be81af1e3a3c6c19f82891ed63e245dc8adf085e035c7ce8b0300560ea41d18bbd176e39fc5dd8b0316a23d7433c8671031a2dac0bb8fa1079e21e27d0c19502ee02ac0448f9f8d561df43524f9d9f3a3dac0528f8915be2ee403b83a907462ef45db80e50816010404f4f9d9ed602947c48adf177206bc78e86790cee3d2413c8077007e0ea41d683a3177a2efc5db80e508160e2404e849703153e26339867100f60a841258f891e913dae02a86730ce23dac03d82a10496093c7a480111f3303840314f6b814a3df40d78f1d1e360cfc144867717362d447b580e91f2a3e6443d8611044609e45c581c503fa1b2c34786e91f362c0c068825f05653e6e03b803501353e663388f9702be174443c4f978ce619c42e88a2c90f719cc517815f10f53e5602a80631f2719e401a8037031d3dae5dc8055177a3e141ce80b31ed62eda7c8c5d112b13cb62198f2c9f1f10ac2178bf89f1b1a5c7c5c6af01553e2603b86730ce20a84125826d044d3e1e3bc86fc9f0b06bc7a74f838ce619c455d8a2f04660aca7bec04f00a22e8a7bac43d0a653d860e1824e9e2b07240fe433f867e3c540658f6100aa3cbc57080d516d93cb603b86711e593d8659b8f61067e3c5406580531e5d3dce1198a2e9ea319cc7a84f6986ba12a41c74f15867e01dc78d8f69014a2e74149804f1e2a064c0d58b5300e23dca78ac33f00ee02945ce8f1b1efa3c547ba4f818a022f527bfc16114593df6339867100e201cc5a98bb11df20a847bcc021049d3dd67b48293009e3dce05586af0d2e1b3c02786730ce207ec78b81c317623cfe150824e9e2b01dc78a433f867e3cfa78acb6d032a065c5a98f15166d3dc626185329ed700ec031433f814a2e747a48f33176207245828f1b1ed20a4c02781fb0d9e1a5c357833f00de064c7b5433f973a3d247998bb103920a4c02781fb0d9e1a5c3578b0500de3da419f8f6b8156033c5b64f698ce210ac2178bcf1d762f3219fc33f1e3a2d4c0ca8b6c9e3b01e478a40a58ce6)) (q (ReplayFast.packedGroup 6 0x3aec1f28b3d16330d841d18b3a8d5303140618fb0828f06b40d58f1d018a030c338814716722d142f48f88828f016c7fe814701aa1b5c5b64147835a3c740c980c5016e012c3398ff50522051c09d8b1916fe3f3c07a8afd02de01bc0b98f610da61ccc3544f61818602dc33886731e2e07ec7b08b6a9ffb06b47fe8fff82762dfa786c4311e193ff67fa813b1ff9102e20581fe9ffb031406186710d0a2e1c2f286051ff60f045bd4ffb9706180c5c34ff996ee3aec5ba4ff784a20b0a7fac1ab02762dba7e6c67305363f3236fc7330dbd3fce30185e09fe30a742f44fed9fda2d925bec1d116f93fbe02a81b1096e04ba7f6c30d178d1c0637887009fd701dc338867304d2092a7f4cf9f01553f9e3bf86ad01553cc618680ab1e62058a7f2c29d0c1d3f8e03d8fa696fb19c4339807b04ce09320a3c137028d04fe09f8b7c9fc30c340b14fdd861a08da7edc4730a3a141a7ebc0571df53f1e14d83409f8b0f3c528416d80f219e43398299058602c4071816d1df203d40c8414d829a050c58a4fa78ce219cc7d346a98d661aa40558423085210b479a8b769f7b3be407a8f1d1f7a2c540a3c147165d08d603b80e304e208d27d3c1d7053e093a34dc7330d353e263428b489e8f0a641044f3d801e00d40c8816e827f04fc597815315a904fe0a1813f15b12df65a18b7d02762bb2783c6050bc93bee14c8f06962f1e4c395c7850e551ee635980aa8f6f2d5478e8b388d2719c4339869311720cd433886730d261ee433c8fd7162e2d2c78e8f8903563cf40b68b2f1632003c0c886710f6e3bec09b8ad8962f04f47eb86710d261edc0a481510fea3c7458b8ad7006e3d1a3facb2d1f122c52393c7270e761e6238cc7850e311a4e09a86930fea3e9c7e0cb6f06aa2f227d4c24f17693e9e78e863f0c660be47acc6710ce60cd44e847f5826a2d4c349834b16a91bb602786710ce63c5c0fd8f6116a11a4e09a86ed1f522d4a09ac1350ce61a4c7e18fc5026a1a4c7e1867316961fd41a281af027a2cb23fac1350d263f0c31f86330ce60d040d782fb0ce63f0c1a081af165a3f1c5a546938d261fd419a8b548feb3c7431f863305f218ac33887f5044219a450647f58ce218ac31f82e312d91a4e3388673123e0af415a8fc10ce619c45198341018a179478d85d3145904d63398fdb1f863f147ed82511e663d643398671026a1fd43f98b511f4e2d3c14581c90d2608f27d3c62b0c7e19c43398fa69fb73d6409a8fc18c5618fc31986710ce6274417b8fa784260b8c4bd4f59826a3e9c7ac8f1d0c7e18cc338867305f227427accfa70f032d541a58b528ddb3c747c48fc11eb104d63398fdb1f863f1409a86ed0f221e041948fdc9fbf1964290868a9fbb2b1433a4fdb866a3f5e5aa8f1d1fae2ce27eccbdd08562f9a189c0790ce219cc1894fd7827a2dba7e6c1ab06893f1e10c813b15ad0c4e126824b0042030c77c4135866a0ca41898fcd026a3f1c56b8b2115f6096c12b8b4d043e2d4a590c03501c23a6209acb5515c63c7459c8fd7160e3f3c590813516dd3f5e12d8257171e087c5e44fcd9f9a3f4e5aa8fd316dd3f560b880f5026e2c827e9cf1d1fa304ec59c4f1d83523c727e7c0790ce603d40c1816e9f9b3f1c7e44fcb965a04ec5a54fc982a22d2a7e3cfc30ce63f160d583409f870aa414d81b69f8306ac33982ad036e3efe15483409f7b04ec7ddc13716311a8e35186ec911f3ea4779888f1e353ee65a8859716b53d1e7a380649e0b00e47824e899d122b5a7dbc523128d3ed60788ac89f67110c2f44fb18ce217a27d7c43901913eb61d48bbc9f5711142974fa9855a3e9e77981b69f4b04ec56f4fa3806e3c127cec0e11f353e2607a8f3c9e1f02c405b8f0e9f0b3e147c48af702ea2bea7c4c17d02ee2c5a7c2cb19169605e457e4f8396ee065c59f468f8d1e2cb40ca8b2e9e47064c5b58195032e2d4478e8b34959b02ac79186d8867f2b3419f8b029ecf04ec59e4f5b8ce22eec75d8bb89eaf013c1448f549ea701ec15086730ce2093c0e18f529e6b19c41f086eb07ce00ac0444f13839215e41004e75809e3c5c0ff857917712d1e3bc86ce959b097c12b8b8a959301340558f67024d2a5e3c886ec941715c42bc8c028eb719c42bc8a048dd719c403e8ebb07c22c2c1ff8bfa8daf036c06b8ad88d1f065c0ce8b4a86b71b6437582b2867f094c57f43078ce2282c2e98a04836f06dc0528f50836f0294339867106b606da158cba50af22fe20dbc1b7035e3c7478d80a51eba1d6c183857505622e942ea833e8aef3c4c159433f814a0cfc3478f1b0ce23aec5d1856f175a174c2bb468f81be03445d38f2d160115de78d80a50ce23aec5d1842f1efa0cfc144857705661ba434786d68aef19c475d8ba304a6095c5c48b0104463cb456e83a9174d0ac678d80a5035e3c740db83070aea1d6c7ae833f05623c6c2bc81c9009e0cfc1448bf90aee2d1c2ea8f1a8aef3c6c2bc857118060cfc144867704a6095c5c88b0b04463cb43098bfb1eb610942f885d5009e19cc3388a3302c23d522bac671169e2d6c2bc8ebb16b10c1e3ad81af1e3a3d740db833f014a3c6c33c86770ce2165c1838b4f0ae215e45b18b590d962d842ba8253169a088c56b85d30aee184c291851f152e2aac25d854a8aef015421a852d07322d5c25d83b916bd) (ReplayFast.packedGroup 6 0x3ec47b0403380662ca40d881b305c6051c59d8fe31eba064c06280c3009619c405586ad0efe1aec36c80a11d763ec41e586db02c60014078823d1ebe2d2236dcb29079606cc28d830d1fa22dba1e5cb3b1fc6409c5b540a1967a2ee45ed80f11fc100ce59481b101421aa401980a99ff22e1a019cb3b1fc60b8c58a902d028e3d7406280b1009605dc019842508561bac7e7403382ee02a40ae815f0ce219cc7858f111626107c1e883cb04a209c460b8a1504762e6401986db0d2b1de434a4b159eb610ac5e340a1965206cc59d8fe30d52028457ccf612049028659481b10d52057c0b982e3205a051c59d8fe31eba064c05880b7009619c405586ad0efe1b643838fff16e23aec57c8b87200e2ddc819859707aa08ec1f3808504a2028457e4af982be05cc0d8902d028e2cec7f18f5d02ea05dc09d8b1515f208d45984b7182e62dd40ba817716462c2c11a8f0f16e22e427ffcb3b1fc62c62594cb2920563ffc5a2502b965219c42808f671d762ddc7e7c13b167d3d9e1718f6716e92ca659d82e31f9e3f8c7d281471eba064c0258671035e404c186828d01562ca4356877f0d761b643548163000a08f48158c01183e3aec7c4502b85c640c27e7c0c5018619c47d88f0d18023f3c8154b2982e62cec7f182e31f4a06bc809828d061a051c7ae8193009619c405586ad0efe1b6435490371802307c5bf8ebb02ea05dc6068b291622165c7878251047540de80990318a021a14785c6711e15404e3388bdb17c63aec8094fa58f863d6a171c2e31f4940965da828f17cd2c668128b6a85c70b8c58c851b03663f448034b19a06e40c409d9037018a02dc3388b450a022cfc58c83e4a06f0b8c09181af203e404c17180c5016e19c41f2900f87460d845ec42e385c63e92801d03b178d3e963548147018a02dc338904120460f92171cfa505c6051c59d8fe31eba40dc0c9804b0d523d8405586ad0efe1b6435d902d0162030c1868163000a08dc12890429f77125c27e4b6787ce0f82584cfe31f590b8e59d8fe3028e3d743548f61206e064c02580ab0d5a1dfc36c815f205a4114584817305c606c45b390031f762cba801c17502762c525b3c14716763f8c7ae8b3102762bf45b5900316cd2cc659a8af91662400e7878b71838e400a584c17716d62d9c0e3825b046d0b8e81686a9028e41140b98333036a2dc40ba817705c62cac3428b2885c718ac31f80f316120b8c08b4b09808a00f41d18b0896e3031405b867116fe0e8c8078b7106c20f92822cb3b018602f40e782130415410e1d782c31707086c0a88b8297ef0e8c5fb504196763f8c0a3903f8d263ee45b2503d8d0a30427d2cb3b1fc61aa47d28bc6a04f2cec7f190269f4b2dac3428fa4a0771a145e04f61851a3d8281cc3a3176d40de354842f085a307c0d89035970e04ec5a4503182822cba817d00716fd40b68169031179206bc8178b6ca0670a34186800707a608f2818d02d0d522f5c5b6868517aa06c4817c13b166d40b606280c30ce217a459d8151014a0d2c5b7502b9d763032814c4a91591409e0d8902582762cd27c7cf8f180a109c608501f97c606c459c50159e5a2f727d2c05b178206c47d28b349fa32f8c0d88fd0a0233fd41438bb49677031406186710bd22cea800cf5d16a207247904f778ce210a42168f7696772cec0d790012017402c1498295173d402e5d7829117cd40068008151170d40068088b3b035e402c0a3867120022eac5f18b61202a2f04186901f085610bc7bdcf7b1819407e80a8bc10392051c5b080710326031405b804b0ce202ac356877f0db208f42cb8c0d1d76406e1f28c0106c20e8c5f95015828e2d840388193018a030c05e80b7009619c4339824f004a070c1f28c0d08563c842bc8395180140068088b3b035e400480a901f203640940d786851f5140962188193009601c405586ab0efa1ba40d78f210d0a030c05b86710ce62ed45e4824b04a2174c159501f967606bc0a3868516a9405659d81af2002051c80a8780a00310c48088147018a02dc33890010d262d3c80f8fb91d760f945ac902386c240861d18b56a03f051c0c980c5018602f405b804b0ce219cc1278feb004a070c57d806f1e4215e41ca8b58a0032cec0d790010d0a2dba800c4312022064c025807101564054355877d0d4a2cec0d7868500e2030c05b86710ce62ed41258feb04a24004583501b8d0a2e7a80cc6851769405e5db83a31eb5405621890110326012c03880ab0d5e1de436786ab0efa1a9459d81af018a02dc33890151d760f841f283e7202e0d842248f2d2032407480d8b0b02ee3cd280ec07117422c0401781770111406e0258f12a0332dd41d18b70a02f2cec33881af202a3aec3428bdf07522f6a80ac685202714045ee5011a016051c06a80cd01b22d2c5bf8afd16f63cb4807c50116ed3c8679081fc967705048058b45028e2cb459d900d8a022cfa805c141036206cc59c834d165d402620f80aa9ff319c4215842f1ff1401e0d98b6e8ee71e143b98626a00b19cc453c335114d400e12882369f53030c05b86710ce6070c0e48fa8a00300ac0bb80869ffb2f1c5be8b98828f05040a34ff5851a0a0c5e44fcf818a030c338842b0bd2307a7c4c59718193d8614a8bc6828f051c0ac86931e3a2ccc7f18b3516762cfc2cb86a916912cee06280b70ce2))) (q (q (ReplayFast.packedGroup 6 0x151c5df4b3b888a2cc63388ff096132eac60f86710ce63004229c5791459108e14b8fea828f051c0a88b7e880b16543b843cd97e6021c1e682e382ba00220a3c1470066108c171840508a62c2406a80cd01b22cc41528beb01492c261718147084610142298be7051e01f478681a100e2012c33880ab0d561df43528b3b014a2f2480983a917be2c245984b3b8846101401982991f1a05445f54453834201c422982991e56114c14c8b3a88a72fdc2298b3b8d0a3c34146804b01561aac3be86a50ce23aec6028bd7075201f43388b3b182e2c2612b843316ce2fca229c685161110162118147080a2fd422980d7019a0364598829b1805114e0a3842305c610145fa8be700fa19c406383e506c20a0475d8f0d034201c4229829b1f4a40dc5d0c57907462e82229c45320252fd603e8671018e0f941b08ebb17e92fde06680d90d0a2cea202c4230066101406a80d701b2300c5f5c87b16f510161718147080a2f9c147867108463aec03e8f0d034201c402580ab0d561abc3be87790d4a1b3c5fb8fa507522fac7968e7f08660f841f38f150af240745b44fa597ce2e8c7ab8bcc97ef051c786807103420b8c2028be7051e012c05586af0ef21b3c33884231d7600cc43d8bf71f1b19c475d83a91e6f05445ba4bf797d62fea43dc07d0ce221ea5f5c28f00963c4c5d34405828e108c17181a100e20c34342840496330d84071841a880b101406680d9167510165d781c9051a19c475d807d1e1a012c05586ad0efe1b6411b8b0917ae2e6412b8361162610141f14b098ce23aec602807d00660ea460b887b886603ac81283e485c700cc3398b0905c63f8c5da82a5068a0bbc58c42e39612108c03e867117ee0b8c06382a107ca403c809445387462f62171cbf7028e2c245f38423006619cc17184530682402a229c67100fa19cc127802507c60f9c1f284330496094475d8f0d034201c4025867701561aac3be86a50e2a2fcc5f58feb0132184c28f8e7510f6114c5d3857917f539d633885d10ba63e5c0af887897cf3c6c5f34bf78ce2108c75d81471e1a0684038804b178e2e6c1498e7505c63e345fb4e75884601f433880c707ca0d8480b4bf78d9e0a4c73a4b099612031c5fb4f2b81ae0364601d0311e5a2f425fbc1470ce2108c75d807d07ca0d845fac68517332fdc6024b0988460b8c5cc8fe31f4a2c2473f903885c701f401986710ce6032c06b80cd01b20b8c1278017019210cc5e88feb161d2e660a383332016108c78681a100e2012c05586ab0efa1a943428b9897e700ac0454beb961e0ea45854b9980fa01c43388673178e092c1278251004a07441f18b9907ce3cdc016808b1625108e28081471e1a06840388c1108462fac5dd8bf517ba0a9414d8bf318052fd6280814720792fae21181470a022fd2211c1470a0230442118bbb051e3c340d0807100962fac0558bf381aa2dda5f5c1470a0230442118bbb051e00cc33986af0ef21b3c81e8bdd068a2f545f98ba48847051c2808c111e1a06840388f2b08462faa795c0d7019a2f3c7f58b0c98072e947ab8bce97eb3044150868517b92fce177902d01512fae02586710ce601ec7d3824f174a005c01281c305263c841ca82b097ab012c78b44238176051c2808c111e1a0684038804b0ce219cc7d3824f174a070c1498f2a828f19c40a3842300fa3aec21f901a8847051c038804b181a108c5f58281053a0a9c15482a317aa2eac5f18bc101ae07240cf8bf5180210e433885df0a5a18045f94bf5887219c42138f210ae6177c3008c1c97d74054211c147181a01c40258c1301b2107c2118281054e0aa41518bab17c62f040cf8f5488473ec40a38c1308860ea46004147828e409c06380b90a0219c45f58ebb07c20fe4211860117ea2fa41dd8c0297eb0ebc1d18bf4a06f012c2168f8d1e2940c606b80cd16093c5602586cf07463c545d050178a02405a5f5c0c70846180460783af17f214b41dd8bea884719c42ef4147a04e0aa40a3901307522f7a0a3d027054e0a0406380b90a0206840388671028e108c75d83e506c240c41d483b517d140c68188bfa8847012c6038ba501b2108c7aa4147a04e0a8c2808146a0630e8c5f6502d82762dda813d015204d3f86338867300f6093c00b86770ce219cc03d824b049e03240e88fe0a04f19c4813902b887e17a2813c6710bd21404603844307522fe20a3c1471eb5409600c80c8a02b10e47d84f4f80660aa47a7500d8ce23ffe15485e89ff30a841a04fe181ca09fa7b3c67300f619c4151824f004a10fc1f24147885a1404038804b0ce23d9c22484391fa22eec5b582e300fa0f8406a802b07ce3e841408287028e17927e8c4391f9f19c47c4c2a30bd13d9e28086790cee19c43398f5f00fa10fc1f083e5004a0d8420d807f07520b8c151824e9ebf0ea4603403380ba00ca5f9cbf3077630725b8cc1f09522d2259dcb131e5a305a598cbe317be2c1c280901485c72f045818bbd0a023cb45dd4147976218145de4033828e0314061867105c600cc5ac8ebb1f624102594cc0516ea3e3c21281770dd52c563428f88942b400c5da43cb8d0a3032054d00d1689028660f85011e1500ce59d80c5018619c459481b30362028401983cb1d763ec436d813b01511b6e5a4842b167d0f2e0d88f6681430284146828f1f622f9a050cfe3176a) (ReplayFast.packedGroup 6 0x1bac5bb8b750d962cc417f8b871653165c4e848b9886e11045fd41cd805e035406680d915fa01dc06b8b6d0a6a0c340658033039a21943338f2d16f5219602b8299019107360a3843d0399199e338867316622ddc5c38b690b2e114a0aecc07182e165c0ae453596d6108c57e4295978e108c58941cd805e036406680d7028e10dc1718c0717a22c3c2118bbd061a165c0ae80d701b22f443388673075e22e410d8c1483971aec36c870703950576338867308a62e9a017c295061a0734017815d00fa19c40a3843d07ca0d8475d8be9006614bc11881590cf219dc339853516622f341da86eb00fe095c13d8b75031a05dc41a45358ce201f421e83e11d760f240ac86790ce63c2c21286eb17f601fc22d8b29031a39d4432415d805e051c0e6842100fa19c421e83e506c200cc29a852e805f051c01981cd087a14bc03e867107ca0d841f083e71d760a54146819f00e2012c05586ab0efa1a943338be9005e05745d48ac7179a0ed4375825701152b1e03e867107ca0d8400c83e10cee0a6443d80c901c63a520aec1cd00fa19c40a3843d07ca0d8475d80330a5e0d6429984a5052a0a34038819f009602ac355877d0cce2fa401786ad0efe1a4435281c90d8e002459e815d096e3cd41df8bfc8ccf0ea429ac3ad07462fc42a38bec839b051c01981cd083a14cc29a866717f21b2c2598ac7167d199e0a38295039a14d420e830d08560f445b386db0ccd2d9e338867300661074199863f0c662d9c5988f8f0d960bfc4e84b67866600cc31f863317221b2c17f8f588a6b00cc20e852f084e1084603854716ee054c60441cd852a0a340cf814700e200cc02580ab0d5a1dfc35d86d90e0e073429a81cb17f21b2c2208b3f0a6612cc563c143181114d60e68295051a051c01982ab0a66129433386db0a6a1b1c5fc86cb167d1b6e3388bf48ccf00cc1558533180a1b6c2598143183514d60a38033055614bc29a8533094a0a541468071033e012c05586ad0efe1b64355877d0e2a0c3428d862b0c6619c43398ba9039208f41e786c70db6177c2f58e9d1586151c300845b0cce285a561cf6516811b6e60286cb16911b1e0cf80711f690aae22084451809073614a828d00e2067c02580ab0d5a1dfc38386d90d76051c01982ab0396073429783cd875a0ea46048547180d073614a828d00e2067c02580ab0d5a1dfc35d86d90e0e0aac0e58147086e3d7a0e5c30d051a067c03886710ce6140c819859707aa08f43fb823b07ce00140e381cd03960944340816302e60cc4042877115862b1c01f80a285570aac0a3803316ce031c153852f075a0ea41e642ab8db60a541188333028e00cc33883a905c61b1c29782ab075e0eb42ef8b990a8e180460c4b9997a20d3c5bd4b67828e0ea436346db828e00cc1d482e30d8e14bc14e8c170a8e0eb460d46c7806619c4171852f075a17a41e6cc170a8e306a171c437088a305a14ac19f028e01c43388673052a01f475d843d07ca00941b083cd05c63d9c1278297172219c475d842f17310f36019843d0a66129403e867107ca0d841ac80251d760ccc025867305c63e9c7b3824f20160a5c05586af0ef21bf45cc8b9100962e841c742e3887a0f241e68f5a852b051c0198bc917ee0a547c7842b0d9640b436d4295828e00cc14a8fe305c62ee43658441166a14cc2598143177d0b8e7f182e3079b00cc29783ad07522d9a171c4371f590a565fb8295033e051c60182e3079a051c0cf80710d8e2ea60198ba30d96110459985330966050c5d446c780f60a5402580ab0d5e1de436786ab0efa1ba419980330c7e18cc33886730d8e02fc063853317221b2c25982ff17a639fc126825105663d640ffc5cf03fd39fe0128ef497a72f4c0a18b3697232f341a78b748d8f01ec01986790ce219cc125824f04a2070c0e886c7088214cc2978fe1171312cc2a946c78d561df43638e7f17210f3614a8071033e012c05586af0ef21b3c1c583cd174a0ac40ff43cd80e2012c0558033079a2e24063852f075a0ea478acba90a8e2e9a5c4c07b0d561df436386710ce6092c1278251038607445c48e7f805a078a1e6c35d00f6012c05586af0ef21bf401986710ce615e41c784a50a66031c12781c31e410b8e03d8071009602ac0a380330ce219cc14b8b7d0846092c1278251002e070c1718aff079a2fe257fc679088214cc29780c9096603ac2a943cd8d5a1dfc34886ab0efa1a94038804b17222c2c01683cc85c701c402580ab0d5a1dfc34886ab0efa1a9457f802d17262e94580835d05c52e4e02585791e412bfe356877f0d221aac3be86a500e2012c5c98aff06ba00ac171c2e3010d300e14a8071033e012c05586af0ef21bf40198bbb173639fc5dc86cb0882300c59a4e7f8066012c1ae8579071e0ea42528bbd086e14ca5fbc147179200cc5fb8f8f0d9640d25fbcbc700f63e9c199900b033e01c40198bf7180a1b2c2208b49180714cc07884a515912fde01983ad0752306c60b84370a8e14ba5e4c671088a2f245fac2a70bd12f2601984450a662cec5eb8bc917e61b2c2598fcf177e050c59a4bf397e62fe45dc841f1fa22fea5f9c42708422eec7e88c0697af0a1c1488b9c979300cc222867117922f5c7c48bb897af111429984a5033e01c43658fcf1f6a2cd25e4c033088a14bc33883ad075217a41518b67977a)) (q (ReplayFast.packedGroup 6 0x10e42218b5d07522d62016c02b006619cc0168b550f6e01e47ea402d973a00cc33c86770ce200b40fe8fe3053221ec17180cd089201f41f083e5163221920fec02d005600cc338867303fa2c5403e8ebb07ca2d640118170962b07f45ce802d00662c5443d829716e319cc03c803302e203d478e8b71164a2e0e3398079006605c407a8f1d00561a4c2cb8bcc96e319cc03c803302e203d478e8bd2962b00ac0198b5916ca033402c807b052e1bfe57f8b8283fb00b401580330ce22dc40168033162a14cc2528b9d20163ef41c58f8f0056012c5b28b4f16b603342bc835d16fa0e3c5a686ff038a1ccc36981fc962b00b401580330ce22c545b8c07d07ca008c1b08ef920412c565ce838b201600b4015869300663e3c5c8887b052e400c0398b150ce601e4019817101de3c7401581a716922dc456480d5170d2e460158b6517071a145b0487b8cf219cc5c840cd805640fa016c02d019a031c0608b9d1fc60b8c78e8673017600cc5f842e380561a4c0198b5d16ca21ec7dc40cd805600b417180c701762e7401986710ce603345c18f1d02e2008407a824f17d63aec43d8bfa97072d7421a8b5885c7031c05d802b0d2600cc3388673086e0b8c21e8b5d180e05c42cb8021049e2ef2066cb9d005a031c01980cd10f60f32066c02b034e2e7480580c7017600cc3388673019a3c740b8802101ea093c5f540cd883a031c05d802b0d2619c43398b65169e2d6c7dc80750846093c57d81c3019a2e4a016c0c7018202ec5ce802b006619cc1d48b83034e2fb47f18f61005a3c745f8c17100422f22563c685158d2fb601583a91706069c5ce900b17d92e0e06380c1017600ac349803305562bfc21e8b830b2e2fe25f6c0c7017600cc3388673005a3c740b8802101ea093c5f58ebb16472c8c59e4beb80561a4c5e68bd30b2e2c92016c0d9083a031c05d802b0d26012c338867316b22d9475d8fb916b62df4211824b00ea2d3457d8251015600b41f58f9f01152fa62cb8b3497a72d24595c13716552c965928b3e97a32f1c2bc8b9a979b2c7459a4bc98c7e18cc17c8210977f0a445cd4b9180f23d0c0b8801501ea2e440644b9d8ce20a742f4802b088602ec33380330ce62e741d48b5d1e3a05c45a080f5164f04dc5934b9d805600cc3398b9996b23c740b88b3d01ea2c8e09b8b22964b04dc5924b9181c606425c4cf1d166a19cc03c803302e203d458ec1371639199e21c8666970700ac01986710ce62d645dc8f7902e1069e0d181a7168a3c745b04ac78ce23dea517c24d04a215da476c04b1ea922e62228439182522de5e0844117711c1e0cf81a117c5102e20580aa8df30a2c78b46678ce20a74783453581d607321e6cc130d0a305a0e6c07b052e03220a9c07d07c1051e338867300f6092c09fc2bf019102965cd8423160100be5838423176900ae0198147005e00ac06580d501ae033406c8b6f16da2bf414d807716f610dc5cc402b8ce228bc0a9802b039a0a942f480a48057054c29a802b028e00cc517852f0a66016c3398299039a0d1417783cd0a8e04fa1e6c67917122fea0a9c5350056051c0198a2f0a5e146c1e681cd0cce1be42a381530d963d4237cc071006619c45d38bd117f62b0c75d819d180e10ac7ab8f531779199e0e6802b028e00cc517852f0a6618fc31986730cce0a6c2a3834505f6130c0a9cb7502a62ff21e6ca2f005e0f345f3468f9e9e2f9a29aca2f0a6a1b6c34780a503991a3e0178a2f028e00cc299852f005614d436d8be7084a3f8c22484a500e219e43398299039a0d14177868f0aa612cc5dc8b3d051e3ed229ac4490056051c0198a2f0a5e14cc01786790a6a2f9c0e68667036e2e2422486770c2619c45e685f111d9199e29785330cf218fc319867305360d142a984b705f514d651783cda01a07360158147006628bc299802f17b61b2c2598b3902862f82015c147006628bc297802f00560ea40e686db014a14d40a98b6e839b0ea40158a2f005e051c038804b0ce6199c5f3842f079a073437e87790d5e02ac0ca816116de06dc5b48579116d199e1d48147006628bc297802f0ce20eb47ff853597be151c5f0402b8716051c0198a2f0a5e14cc0178071009618cc339863d00562b1c14c83a90a6a2f9c7c786f9051e1a3c055870717ba199c60347078b2e1c1a347c1590ce606543478b6f05de0d12383c35d0532015c01986790d5a1dfc38383d507ce0ebc1d18b830416004400e802510ca03ac2a98bed09d60e0a37ccfe30a5e14cc31986730c7a2ef45da86678a8e0d1417784ce8a6b0a6433885e50c0a22e2015ca2f005e051c038803300962cc45f3842f07522e741e686fd0ef21abc055819500562ddc5b7815b85362faa015c02f145e2cc45f3842f00e200cc1d48b9d0096051c1e686fd0ef21abc055815b02c2065437c877d0d4a056433c86710ce60f24333853500fe00ac04483cf031a218a1e6c0330a5e2e441ac835d079a2ea63388ba180fa0f925cec281051e0a4c8058b9b174e01ec0758b999e1203225c8c42f006614cc252852f00960e3c1d685791e292d9e2f585d30dd523b647485d511d928be0a384411e6e051c21b83a9117305445bd46eb8ce63e5c51741cd85120a4c5ce402f828e00cc31f86330ce219cc199802f0196035406b80cd01b22db429a830d15fa01dc0e688b910ca) (q (ReplayFast.packedGroup 6 0x4dc0adcbdd0a022f8a09bcb3b1662199c186841d1efa19e42a780a9026e03c45fc8c0d029a40a209bc41d0ce614040548b7f117203c406e89cb01561ab43bf86bb0376058a06ac0d5177503be20b83cf0fa5035659d87c2805b0354016903f01de0574365838b02b6012c80986cb071640fc7ae82b3158e0c3436580e700aa19c4339842b0b2e1fcc3fb8501039603245bf877f0d5a02ac067813716210ace365838b014105760ad80e70ce219cc159815d17b90ace07380550ce60c341598ba517f230442bc86eb0fe2032415c806885670c3433c86710ce607fc2978533096e154c0b882b30b2e28b45058ba30ade2eb2159cc0518360eac61141ff861a07fc2cb8685161107fe2808c1e83472d9c51940ef81aa00b420e804b1eba068c36584371efa03bc5d28bf9029a304405586af0ef21b3c78940ef805a3d7406a815b03461b2c21b851b016a012c338867301de05765cf8bdb17ce15e42cb8a2d02be3e5443c40ef82460c34077815d158503be1868f7d083a19c433980ef0b2e072c516877f0d5a02ac06e8b690af22dd2077c41d016a015431f8633175e2e1c0e480dd01561ab43bf86bb0db208dc1288f1102c603bc0fec2f70259068e0d1843503fa1074025850117c62eac60f8b7f1826013c06e8fe70395068e0d181fd97ba069681e8c0c834714045f18c1f061a165c5844171844a18342c7415b805619c43398add15c62ba4579830d0b2e3a24365845315cd00b6333804b02b62d745a580dd005a2cc20adcb310cce012c222802d029a14045bf80dd1171053660380dd16ed050e5ef80dd16dd03660158ad901ba2baa06bc5ed140d03565dd80d5178e10ac5cd804f00562b7c073805500963d745b580d701b202ac0678b0300ee032409bc03501ce01547ca8065056a3e6a06ccbc708562e6c02786af0ef21bf450a86cb0a662ee4252835d17a20e3a06bcbc700562b7c0739019178222dc21b8bbd073a0e9c5db8bc300d700ec112806a81ab00ac56f80e700aa0a7406a80c9001a018a06acbbb16a211143e1404b80960a341458b9e80972efc5da402d888a3d74025802c819b2f7c5ed83a717c9012e20e84431efa02ac35787790d9e02ec14e804b0dda2d3a025c41d08863df405586af0ef21b3c2228f17174a00ce2808baa805b2eec3e18b50805700b401580331ec500ae01986710ce6012c03e802b02e2008c1f2843d01a900ae016802b006619cc0668ff916a1033609b802b0ce2012c75d8b59079200b434980cd1e3606dc2ba8f39111a3d2479682e2819b3d3c016404b805a00cc3388673019a01e40b880211e7e033478e802d01ae3c6c025802b0d263c8c2cb8f8281af00b406a84452019035678e804b01aa04ec0d28b7e81ab2cbc0cd8b44819b00b401986731ff200b401986731f7e0332025c87b0066050c01680d5029a012a06ac02d0066035406c815b1635012e43d8143026e19c475d802d0056012c5a78b5916a60a1406b8f1b036e10bc2bc90010f663d4a0a1c143028200b40198673054a0d14177802b02961fd20a6c673054a0d14177802b1f95050e016863f0c66050c0a68f1d16360bec7e6414d81aa00ac5a54143805a00cc31f86330ce6050c1408345029a3c7417d414d80563f220a1c87b026e00b4199802b16a62d6c5a7814308561a3a0a1c02b16b601d4016804b01563d4c3578f4b16a104de016802b006618fc319867305360d1417d8f1d1f9100b60158fd30ce200b475d807d005600cc3398b99005a035c338807d006619cc09b817100460f941d48433087a0f3209bc02b026e408c5d44137805610cc17140d78ce23aec0158033087e2ea401183611df22d5c1d18b58805b050c0168fe3019a19cc03c803302e203d478e8b25028600b47f180cd0ce601e4019817101ea3c7401586931fc62c62016c1fd028600b401580330ce6402c06b80791e3a05c407a81370346069c59e8441029904de016814303fa402c06b867300f200cc0b880f51e3a2c940a1900b005a07f406b802b0d2628bc1e883130ce601e4019817101ea2c6c78e8bd3026e2c5403a804b01561abc3bc86cf0d561df4374825100561a4c0ff82b2945f19cc03c803302e203d478e8b8317a5035e015803316ca03345a98b5b16b22d3c03a842b01ae068c0d386cb1659035e06b807b00561a4c02586710ce602ac35787790d9e102c0fd85cf038628ba0fec14303fa3f8c5b880cc963323b458e8597165523b65f48b4883fb00b40a1900b03fa21ee0198fbc83fb0e2c7c7802b16ca2d6c5a781fd03322d2a0fec57900ea00ac5a980d70096102a0a1c1fd0db6050a0a6c533096605345a1414383fa00cc016887b028601e478e867302e2005407a8023072a2c8a09bcb37026e2c7a0a1cbd7005600cc5ad8b59169e23b429984c309662cb40a18b5e91db00ac7e78b5100ea2d4c06b81a716c23ddc47644ff89fe1dc243dc1fd0db607f443d8f1d164e00b458d867300f200cc0b880f51f620a8c58c8b24964f068c0cc8b2e9637035406b8b6c9633109c03a8bd70ce601e4019817101ea3c7402580ab0d5e1de43678b8917aa2c565998137163521ee0fe802b0ce20ebc5b185df0c020b8e1d48b5c83fb00cc33980bb088607f478e817101ea0b8c59143e19fea40445d842e38ce602ec01981fd02e203d478e843907522c9c5a041fd8056) (ReplayFast.packedGroup 6 0xbfc33c818d01de0c340a385971eb1051e3398b87162605dc42940ef8ce219cc5e38acb16062dac0bb885301de2162050c17100660e2c01680b1018602dc33886730362051c7ca81bb002200d412780a0837702c405e80628143400c18686710ce614040508b7f1622165c0bb886282e31aa401641378ce219cc5dd824b057a4012040c02b1d1100ce038802d032603147be8b311f1e402c0198bdd173e2f9c5ed8fa906ba15e40408b3901e204dc2cb8bb5005e2df45c7803100121a443bf86ad0df602ac7b480cf205d04de040863f0c660bfc5cf80c516622f9c3ad8bda8103048c280901e806718cc01680c5166218fc33981bb010200b40628b310c6619e431f803305fe07f409b8423031a00ac14a81ff17462b742b78171175907fe14a81ff02e2282a14ac673139e057c42b41ff80562b9c5698ad90af205dc42b41fd805619e43398af3175e30140b88c230ae6273c7f6815f0846063442b4033810218cc01680c5166218fc0d8814702e20bdc01940818c6600b40628b310c7e19cc04081bb98220ac404582ff024f0cd44e7408b83620f2a040c02d018a2cc48058633032618fc04082ff0116108c09381378ce219cc09b830d165105760158adf061a06ea093cf8f00e219cc5a48c17180a2e1c7f680f101ba273c1c68ac881173e3c7be86790cee105c0c6808b024e2e9c5808b6907d605dc42a41278cee19e420b82ab03f9022e3398c171626022c1f5830d1389020601680c51662402c7c78f7d00e206c40ff8a1516fa14045cb8c1316fe108c0408b10811701c460b82951ffa2e1c040c3eb01a600c47d0402d8ce219cc016807b052e093c00b808101162d545b286ff005a01ec3398671052e093c00b802b01162b5c07380c901022d945a78b5b16aa108c33c863f0c6619dc5ac857902ba0bfc0fe84170d0a10dc5b0408b8ce600b4338807b052e093c00b808b024e0e2c57f9012824f00b4118808b005e2df45c78031173e013c0408fd917ba01c480586730ce201ec14b824f03862f6c1ae815d167203c40ce80090d221dfc35680ab019e2dba045c071010219cc016867100f60a5c1278017049609442118b7d0c7e18cc0cf808b07162bfc0d2812702ba0bfc11b82e3158e3042171c6770c1e19e420b80a103fa1754183423781ce005c00882b2824f00ac0938ae8834b03ac21a80c8824f00ac579842b15ba013c093408b8102402c339802d0ce201ec14b824f002e108c33c863f0c6619dc7c7815d05fe069428d81a7082e022c5678b3f18220ac46038b0d140a273c4ee80d3060a1b1c052c4731cf1022e33b86790846105c03d82970ce219cc1258251049e3df40e182310116108c118867103fa0aac0528237174d07f633881fc855719c42bc8bfb161608de1f585d513bd07f650283cf13b9022e0388b49182e0a547fe8c0501e2022a0d2c081034a19cc016867100f60a5c127801716fa108c1258251010201c40cf81fd01ce18cc064844702e2057431f82ff006700cc33886730a02140c60f8ad1141628144e7859506160c14340877083fb3e3c7be802b15d2049c0a381a781d610dc064415d8ce600b4338807b052e0574127414780562bcc054c68515dd0206339802d0ce201ec14b824f084619e431f86330cee18f4333841701521114221808116c22d645ad8b5d15f605741f582ff165a134c25489d6810300b40548443088a02040ad40a98ce619c403d8297049e005c0a385e4810301c404086670ce200b403d82970ce6093c211823116762fcc0ae80a9174a2cfc5fc8c07161a303414880f10952034c56440a996763df403884230cce19cc338807b052e093c0e1824b04a22df405480f10a02304c6008b971622022e1ae803107d6034c04580090d2a1a9a0aec021002e18fc31981fc824f00ac56e8aeb15b62b4c148803107d6034c06acfe9011500b63388673005a020481f819f033a1c1c5ee8b9f176a2f9c59c86cb0b2e2f6c2bc8f7e810302045aa8b3b034d020659d8706805b012c7ae802d01aa40fc0ae82e301022e7c59c80f1009e0e2c80984410a66129409386b70eba1b4478b40818c7e18cc17f804b0ce219cc1868081174a2cfc608804f039203c44e886850baa303410084410a661b4c25287330d72049a040c63f0c660bfc025838b061a06ec073830d0ce219cc3e787d113a20f4428088ed0b2e0f4c0788baf183e0aac0e48533094a1b1c09386b70d6a1d743bc86990dba1af4004823702c600a4040825102e6026c58942e382ba035431f8633005a0bfc33882e317ba2e7c5ed8be70af2165c50242e38c6603540ae903f0c7e00b417f8673061a0b8c60882b1139d0b8e0ae80d5207e0c3431f8633005a0bfc0dd80e700a619cc0318037006a3e4c7c288528567089403241bb805619c43398b2915e5057606a903f0c7e18cc01682ff009600ac56f8bb517762e6c59a8bc7009e03c421581372076110429984a50d8e049c35b875d0da22dac0678b03006a3a3c5c581c503f504de5e38acb0ce219cc5dc8bd1139e2814077c30b060a140c340840481ab18fc319802d05fe00ac33c8677053a199c06a869316aa2d6c56b8b5100a6039c09b8443019201dc0774137965a1a4c2cc8ac50c6619cc31e8b3b16b2134c5b084a913921a0c181830909fd035614e802d0ce203547d9863f0c660bfc0258f5d1676))))) (q (q (q (ReplayFast.packedGroup 6 0x15c733402b80562bca0a6c02b15dd050e0158aec826f00ac574413580562b9a077c02b15c103660158ade81af00ac56e40d180562b62067c02b15a903360158ad2815700ac56b40a980562b8a045c02b15e1019e02a8f3a80cb157401340638b8219fa025c76b0dc900ce00a8023072900be02c839a805b0004339833d00020a6c31f86330ce60bec0d7834080130cd4484400180023f04000834b02e10016004869b0da500060008159000a00bc09a8219005900be0028fe300ae000478e81590c7e18cc33b82f902da1a4c77d8f4704fa00b400880e300c900b60028fe300562ba456f80330b2e2bca002c0011e3a00b40ac8693005600143db8ae317ba2e7c5b7819700ea019c10f8225171e2f940e2804b04620c4c14b802f057a033c031900b17ce3f642b88f20809701d45cf804b176a3c5c2cb86d317ce1ccc33386b317be050c80440678056022c57140058002001407380671d31022e03380e71e99019e01b80790cf219cc79e40638ce21782030c0391d1d00b6026804f166500160ac869300f200ac338867315ba2ba456c829103320014579859715be0a5c12780211df206b4054400580ea013c01586710ce60a743338aeb01b2107c05586af0ef21b3c0028201038607241278ade800b0a7401586710bc217a4301844315e215cc573400180021e04000802d1fc640fc1588b590cce00145ae83a716c500ce158802b15ce199c575815b000b0a643388ff2800300140008fc0800b00040ff802d000200cc0028067061a0184074805700c5021e0e781f280cf3f8c0454005800a00b400080331fc6015c045830d00c2021c7cc8066810f107c2158c1680cf00b47f1800101160c3433c86770ce219cc20b80670fe60f3c3f54067805a3f8c000803300ce08543158633043a19a4002808b061a067c1f08f5d0cee19e420b80ef16ce021a033c02d000200cc7f1808b061a018402b8066810f021c0668b6d01a22bf2066c0db019e2c12043c0ab0d561df435280cd16da2e3458281770062096c04340cd867e15da030c6790cee19c43398037006a3e4c01d8f850832218c1e7885c800b00b400086db088a035a000c02d00ae00ac14c800515c60864066800517ba00b47f18bb500022f9c2cb802b15c6039c10c8b6f00ae3d1409b4005805a0a6402b802b000a2ba410c8061019b082c0088e8480c3018400281a700562ba40168219000230447f18bbb033e2be414c8f5d180e053421280ab019a068a0d3c04d00a22cfc1558bf88347039c10c82990d5a1dfc36c8ff71fb9033602b80cc800b00b47f18f5d00c2000400280e704320a64050c0570142082a066c1c3041500160cf8fe315f20a6402b802b0ce219cc5798adf0856165c18687f70fe6072c3bf86ad0df61d6405580d9034e06c456a800515ce03343068af1179214b40e78ae515b6159451440cd80563f8c56f830d0b2e19c433981a2800b10ac015835d000a17ac30685d90ade2bc2002c6730ce21fcc0158a330ba60e3c2538e8b0a8e2bb2000c061005a0a643388667088a0ac42f28603019a00b414c867100c211142f286030562199c0008c0717f20e9c6074001805a0a643388061088a179430182b10cce17347f18f5d0606086407382c305c60c341858001000a0f2c5bd40058cce039c10c80571e8a0c22000c30d051a0944183819f01561ab43bf86d904763f7400081c7079e0354138800507972dd41d38ffa84e32e541388b0e86170ac42228673009a01443cd8b3d03622192002c30d051a0c1c0cf85eb01561aac356877d0efe1c5435d86d904763f740028163079e06f474e42e39fc60b8c5de430981ba033c5874307884e107c5fd430380562bac573815b874e2bc2030c15b005a3f8c1818c0d17760c3481e802b15d2039c10c8c0d16ee015c33c86730cce153c603853b00c200dc01a8f931f0a2182181c303060e0d345bf43078d0a0d345c34305959a08f2181c02d0532199c04080e70562086416486030606140460943038a0230741d38c0085c72ee41d38bc28563110c36d42ab83621b2a0fec03b1d0100b60fe802d1f810a562818770846f013c10041ff86962f3a0fec34b005a05c61a68b6c82bb1ac405540d79f0214041a78b7e81172ec41a78b6a806700ac570802b069e2b62016c6710ce600b405b80c3016203140c9803316aa2d6c5a78075009e0a44354903f16ca2df4211824b049e10ac5a68afb04a20044018808b01aa033c5a5408b80562b5c1f383eb16ba3a1415e8466806700b40c980c3016e00ac338867300e200cc0458ae3173e013c7d4817120162f9c7ec80d7176a00bc1278025046e2f94741857117be034c79040d7811605c45f3802d173e2f740158ae300660e2c05880bd0c7e18cc338859701ae0bfc809900702ba00d41598be50ae228120aec6790ce22c1c0c6817710b104de5ef8bdd0cf219dc3388b07082e06341f5817710d5035e1c581b1202502860088064811700cc01680c3016e00ac31f86330ce219cc0b880a115d22e94608808b05fe05745dd824f004a08dc6078e830ae204dc06b8c0682bb30443388673061a27442ea89ce811705c40508c11011600b2050c673005a030c33880b70142093c0128033028f031405e839481df19dc3078c171626308c1f58eb6814300b431f863301420bfc0b880b1017a0574797863f0c66) (ReplayFast.packedGroup 6 0x200432c846f0a461bfc39684ff0b761e64256868b02460ccc19a87df0fde197c16b82f88807135403880750a3e1d6c39587371dc10fd6150834287e716fc33f418186ce3aba036c07100ea01bc0c0880900da1ce4400851507ea1fea036c06d103e100c38a418183021efc196850a830320343cd881f0c9e01d403781810cfe17242e385c30ff6206440a837707e5142e3cd806d103e2034325850b10020de438f450b86061914285872f00961c143e4418180da18f40c0830306f220023cdc50f0e72200238ac80109330c0c31b8ed283031c5440f406d8302100c400880d0f36126403687bf0b920dcc40f864f0cfe1c563388633102a082c2ac87150b021dc62b387138b721d4a201c07100ea1ecc37f406d8f36060403688010e72207c327807500de1c4c19487ef0ce619fc27384028e3f1fac3e9471386e6207c38984d90f9d1c4e3cd81050e171934296c7eb091901b6022879d00da12641be87f3101a1f24086802705a61c14370852d088e19c43b8470580de01cc13181df1d7114b640f864f0dc2111c38f43f3889a0fca0c0c79b0ff61fc424c8373103e193c03a806f07ee1c2c38984470a5a203438a88150ce21c14082807100de1fcc0c0879e8fe70cc43cfc79f02261f223f8cebf0f350e262e483818702004c1c4475d855e11442c485fb87c21a842fd43f387e61d7438a44038806103c68347b781ca027a3cdc79b100201c403a87b70dfd1fae25483e28f6f1e6c40087b38f661cb438d87d3103d1ce640f87b710121ce4288872d0ff61c6c1ba87d28f6f01c403a87b70dfd1f4e76087cf900a1f0e32e8ed28f6f1cb438d84e308e212143d9c37910191e6e038807500de1e6c28a850f0ff620241fac44b0eb61cbc24d83f48f370c4c31b8ed3103d1e4628f85408f1b0b44191478b8e321cfc2b3862109091436291850c8f1319c433f478585a20b9a3c0c09903211dfe16882aa8b3f3bbc223859e8efb1984269477b8cc20be23bcc3e1093e16823bbc47506251dd616782e68e3f1c7c33f47718e2a20523b5c6530cfd1d8612183228ebf17442cf475d888e1c2a3adc51f0a11142e03880750a151d6638d84868eab14b41f2474f83d61b8a3a6c5ab0cfd1d2e0e085448e8f04441744743888e3bba09fc2b7027d1d06314867e8a1711b4285473b82260b9a39cc07100ea143c37f88008e67090c0e5473185a2072a392c1d104911c7e2e08815101a1c5603a80730e1d1c4608982708e1f15642d0470782260c4a382c7bf0b8619fa37fc4710a151bf60a98ba106c23a5237dc51303211be62e484188def0404168816880d7039c035435b84a6071c1ad46a9808a1aa2032c55f00c91bd628a8ef08de3145c33f46ef85360b1a376c36b06d2191a146c073051a3cc2182c073051a0c3418246eb886a3aba374c11d0a2e0632373c47506051b962218eae8dc70b3c75c46dd80aa06bc06446db836204b236cc5c106151b4e0078f4c8da3003474c46cf8c1619fa365c5150cfd1b261a182d706451b1e08c812101ee3ae2362c0e71d311b0e2ed80c88d471a541c3430f8d460c3a175c2f105d6191a35ec5bf06151aee220802e8d73130c01746b7886a119235ac6070cfd1ace1af838283ab07540f946b18c9e19fa357c2850ae217bc75982368d5b0aa42f346ab8212079c01346a9892e0e1a352c1af00cd0d6e141835b04711a6e01080fd055607da34cc5c304f51a561b283630c8d09d613a867e8d231e3c343468f80723a6217ec12f0cc20bda17ac2f50c720bf206ac06f01a91a0e0278f208817013c2054681806e3a6233ac0511e2519b62148f688cd7160475a46698ce63af2159c0590565069602c81a48ccf0efc758456b8c9615aa0b1c07102c507ee02781fa847301cc11c43d580ea0f521c7c051071d0226037808889131934244448d8c9a1232245c64d0915121e3268486847b01cc11e44858c9a1212315c32f1075189e1968e628adb192c2b645678c96159a2b4c64b0ad118363bd87748b7b1dec3a545bb8ef61c922dcc77b0e8116de3c286e28b6b1de436445998dee1bd22cac6f70ddd15d637b86e68a5b1bdc36245038e761ce227fc73b0e6112a639d871e89471cec38844a18e761b0a24fc76b0ea912763b5874c89371dac387446b8ed61c12229c76b0e85111e3c8874e88471e443a3441f8de21d82202c7330ebd0f963c6867487c71e2c33a43e18f1219d21efc7770c4d0f7602786f887a7038401a8f4c87a3145c76e43cd8cba19aa1e5c07b1d8d0e6e03d846a873301ec761439780b239f21cac0e91d0d0e4e03e83dc814701dc051409f80ee027a173c65305cd082602b8208867f01f41ef432580fa0f8a190c6710b6d084602b8210841b015c106420f80ae083a127c07b049d091e03d8246849301ec124424b80f6092a18fc07b1ce5093603d824c863b19cc18f43138ca21272185c6710b7504b602a812c82670154099406980a601a204ec0770139026e03b809a82630154098412f80aa04ba184c65109450c1e328849e8607194424d42e98ca21282172c6710b710b8e33885bc856319c42da42ab8ca60b92138c65305d108ee32786688417193c33642018ce60c920ffc6730641072e339831c82d701e40b5416980f205a20b7c07902dd069e02c8396834701641cc402d879200b20b8c6531d5905b61b3839282b7)) (q (ReplayFast.packedGroup 6 0x7ca5c9c32306890e6e0eb839a97230a442054b8f887a14ba5c6c5c10aba0f6415842c38586171c1644b558a262d522f0c1cf0421177e2ef80c70bc12e2e12182789713010404d4b8789b6137c5374b8380763a6258ec0e716392c662bc8b1896ff14640c84b7d8a2a0ba25bdc47109092dde39b854496eb3b942a24b718a9219fa5b7cb6f076a0eec7214b6f9c4a0f047154b6d8a2e1dda5b5cc6518d20e746334b69873a31425a4c3a71691020628d80c1017a014c00c801517523be40404b678e3212225b2c5d30af52d8e31c84d296c30eac1db8c9496bf2d7c71383c31c552d7e1dc83bb1c8d2d761d183af075a38d25adc3ad07520ebc7294b5983921a0a52bc28b14ad2d5e654839f193d2d562e3867e96a7014c07780c100ae014c00c8ba916a300b409b43ed995a0fb46184b4f9b360ea46cf4b4d9b620ea46d54b4b96960efc1e08e46969738fc1e18e4296930e8464c4b458c8218d42674b438ca639ea5a0c5150eed2cfe59f8d6d02f233da59fc17d02ea33ba59bc5c90132106a598cb29186e30940bb8c3496532ca4614817918b52ca60be8175184d1f6659f87d88f5b0de423787ad1dad1eae2ab85668d9711bc76b44a78d96016402a8053002a002c59487ab094e047459b8b3102962d041ce8139189d2d0602a805302723132598c05916620ea41da8d1e966301640298c3d073a30ea253c4a70d96030405e84ed0a622cc402a805307520e7462a8c9d0272125c6214b2996521f6436584510fca162c3d24b3f88a21f9259ecc4d167704f46324b398752352a59bc01900160e1a594c6cb00a608ec5948b3107520e9c65c4b3180b201540298ca70282355a253c4a70d9601640298b31196a0ea47224b3588de1212253c6cb16623b4c02a80590996197c3eb83bf094d1eae32f87aa9667016402a8475099d2ca606080bd0cba14c2253c05900aa014c65a8c55094e329a365c6cb1da61b2c598865f0cde1e942c58b290fb92cc606080bd0f8614c23d4c14518891b2e3d486ca965f04f46194b2b988a04e461b4ad782a2052c0a08d088f53030405e852e8d971ea4029814d0c9e03040578ad708ca1b2c06080af08d217142324ad780aa014c59547a989ea197411d80c1015e2c8c56b84690b161ea2596cb2d1c9615c47264b2d8ae615e472f4b2b9aba05046584b29818202fc057805900ae11a42f38ddd1c8215e472b4b278f3e1cd2592c65f04751ec613382c28f5b3b3424247ab80ae015416782fa8f530064005838700b2015c3d587a90f5a1ec41bc81c11b4e35fc2bc8d9a964701540298b2318a204f46344b2382a205046964b1f8e421cd256bc0c1015e2b5a58ec22500d12c6e0e28b19852608da58bc11d022e145c1814b159d563aba589c47b16230dbc3234b0f8ca63a4a586c18d0df603d477b4b0b887e16b41b7833e96130f8424f859a8e5f127c3974b079092041c4c94b058ce619fa581c475160319843234aff86f22bf62ac856695f7144c2a747c98a3e1f24310861f0b363c9434347c98a3e1f245744af989c61624579c3790f15120631084810ad52bc633e818d031600f404f4aef8b0a155c2b383f109461d12576c66109911dc62ac87710b352bae16a810d05cd2ba628f850495cf172404c827a95cb0ab42fb4ae38b1e08ea570c5b90ecd2b7e3228eb895bb02ec05c807d00f618d45624adb820e285256ccad919ce0fa46714ad987d60fb46a74ad78c0211a256ac44b06ea38ba3f5c7eb14592b4e27787c2946714445194ad19cd61a22567c37b0acd0f7e1ef8acd89521212565c4a907bd2b1e28c8416958b0c2c17185bf0bcd28ce2e28a329587143c2758776946701f403b845b082d28be2ac8568945b1394514c471090d285623784db090d1ba603b801b001a01e4374818894170f8435085f48ed31da41f049dd87c2114c2b349d18f1e1a22187c329061d273e1f086a10bf122e60f5827c916f22e445b8d1302f233ca45cc8b91ad1272e28f8506938b19f40c64909803602dc09648ed88e21d663ac878691771fac24248b99a1a05f467548b782ea05dc665487b853e075c7b648798532073c1098f6c90d7010404f4863918a0ddc45d48618baa1a7c3c98818861f08cc18741db83b60774323485f8c8e077419148598e561cdc2a04857839e085c7b6435d88560d742bc838e90ab36340bb8d7090770fa41f78d02903f207c29b853d1b45207e719853b1b41206632b8688902b110c0d144c188f613041b586468e0f144c27584750e0d20362ac856a9013011c35148058fea032403c832290032c5c28347fb85c617041c9435b8b2e0d6a3fbc0430239058e0ce80f102c51fd603d82a101911fce75d84d10fe3170419042398506071c12982388143031c05a80a08fdf12cc3efc4410345060621d81808fa70c641cc47cf8b3a0ccc11881ca8f9313fc3cc872f093e17442cd82cb8c3a1a1a162c2cb01660b123dfc2330ba237a23c0c5190f011ece2228e8c8f3f39ac343479d865e217a3cdc5570ad11ce623784d7090d1c7e2ab85d30ad215f4211873c8b7711bc2dd471588de135c2908ee3090d1c162a0863d8a061e622ddc4d71fbe121c38d87948a1718e415544038a1e19fa0b4c50f0605048607a816882370484007811a82470ccc7ef407581ea05aa036c06d09aa207c03880750806202427784f1100a) (ReplayFast.packedGroup 6 0xc543178c0d1dee063c3fb811d04fe004414b824e981b0084011824f018e2e82317c0c3018a18ba4bac32712e9302600981f497eb11ec0134315862a01225f8c47115d21cb438d84e5090e04143c043158ce608c41e48bf5062a30246068bf1133530362d085590ebe26d2604c5190d612fc623880990a320f243a987570e3613fc37f8159031e04142458373166e10cc5f84bf5847e19cc28c82310d620c54604899b0a3219cc35883c9181a116c307858117ea26da606c5190ce61ac41e48267936e099c4d74c098132146403e843f174200641b08b3708be03240b2818c97e32e840c780230026047218ac6730a321ac44e040498092210418a4bbd8a221ac2427c65d0991212e288877988b6153a324c4a90e890c56024823107922ef43268eef0e521924311831512ee057c424464992f621340af86fe8c5f093c0128ba08c530cbc425459f8c8218d42644505835203ec0b5417b88e21d4c3ab871b09fe3032024c77900923aec1e4823117e21444339867f0c9218a45f889c10b3e266c317884f10a218bc238875f0ea61d5c38d84ff0dfe14140bd8523090e30244d2484f909e26d423885590b421d4c3ab871b09fe1bfc282817b0a46121c4d18c0989aa13225f8c9c117e226bc3e48c08981b1bfc0bd84869813099c4da4c0796262e82602c15906392f0e2ab858313b91de632780490ce60f2433f851104621de41188bc2980711445ba4bd189aa1f0a5e1cbd1173a2f0c600c64d17fb39dc1204bfb859a0c725fcc7650be92fde22885f497e7195c2e9868697e326643e4899097ab1354775481f903e29f23bccbd1178619343bc832f0b3d207e2e98a768ef31f24427467b847619bc32e84f48cd717442ea8aa6880317442ea8a78857f0db4011864f0ce619742698b1305ae04b208fc5d1103d012611883c9023e115c1eb843f0cd619ec28884070802184c307804913822f545e18779136e099e2ac85a10eae13fc120c47115d101262c082bd04ce02d406082411d7608c403e83c90ac201245e182bf17ea21244d3899f1362147c0de838d1b550126339865d023601a40248bef804e0b7c542c47d0c8d19ae21f8457150a184a333c66b0ccd2efe2388bbf0dfd2f1e5748bbf9da21212542c2bd15091c4e2ac87130acd2a1633986b10b22183a423c52315091b7607982fa890726945df89bc863711f4094877c857f21344d589b30a3e06f41bc8da284d3011c1c3411f8636211c1348bf7057e0fec15e823107922f0c08f823109063e2430744838b022fd444f411f879208c45e1864d1742008c009811f06c2120a15fcba106c209a45fb807d057e0db411f86731d7608c41e4841b0d621b3c318831d0dba2fbc4e04847974219cc120801317e227045ea83c904622f1a241c997109a2e744d584830a3e06f477347798ef2211a5f8c6b117e6101c0fa827e86372e84011867304620c6c0b580b103522fc415e8bf907922f545e388a297f32e840118013023e0dbc1b6864f0d62191c1fd8f890c1e19947a6814497eb15642d087530b722bfa5f8cbf517e12fce2c586b107f6185a5f8c1590ce608c41e48bf317e20fec3588bd5178f2f1c4284bef97aa18a426984f3178e211c424884509c60de45f74bc7865e188c4db4bc3978e2f0a5f9cbf717420d841e48997109a26ac37f872b0e6e2fca5fbc45b0df92fce0de8bf30836112474d4bf587fe2fc23bcc779134d2fce1fd8bf19f12184a5f6c43f0c251c4e38985a097d70e342bd4be3866a28aa2cfc62317c6167a5f4c3791d812f9e26a8ed297cb0cbc4274be38ba226d25efcfdf13412f7624f87970d112f5e197885097ab19344cd4bd38ba620625e8c9a7108e26ac5e7c64b0ef315641978778979b13541054595837a2dd218ac3e507c2165424f83148ad31c4c2b44bc9865e21225e3c32f10892f0e4c989970c96188a5cec32f1099137626e8a64828b05145ce4bc183ae0a7c1274bbf8baa3b525dec993108a25cc4cb864b0ab20cac3bc481f8baa26ea311c5590ef1120e26a86230a6e14f440f84831a35188e5de8e2f0a72367a18ac5a10c46156418a897689af135c4d24841865e0c9c42047438e861d7a5dec4831a4214e468c4b0d8a262c32355c1ef0d550a360cf828c860b067c182469b81e61a6a38fc5830e3d2d9632b8b6495df0ddc5774b8b81d21a025a5c449169505fe195817e96bf170c5c54b49875e2d225aecb5d16bd1f262e887c896071944581450d88e6143233ac28f0ce919b6028866c971f06b45c74b378a322cda5a9c5830f352b2615382108567039c15940cf8ce605bc01186711e8203145d081ab0001020633980170ce202fc1278015017a3be47ae805500a6033c05580f100b204d400c80c1174204dc2138b5300ae035c1428081029a14cc252819d0dae2b221e5c5af07950c7e14f831e9777156c2d0406d8ae201b25dcc43d02a52ede2ad8778976b18e40e54bb185ae0bda24cc67d09312ebe2c0823a975b0ddc2b34bab8042003c0fa41cf839e08323fdc7fb06412e9e32282fa974b0b4418e4ba384263f5a3cec3270f392e7e1bd880c973b2b5c629813918812e6e2878312828b2b5c0a2814f18652d6e2c4858715692d2e1d48b6e8cd72d2c3354667969632cc3338cb696972d6c5a54b9994f60dec52d41fb838a0a440fd4b9792920dec4994b9583a2))) (q (q (ReplayFast.packedGroup 6 0x3bbc3948e6c867f0d8419f4c29879e1f2260ec4e91881303e2ad85d50f9e20623abc61f06661674283874384621d5a344c3cf0e860f847778231093e39ac0e583330d11300623a84ed06052eae221802e8ebf030c0d98eca8eb70ccc5f845b59dde1ca41f0849f0a3e1d6c57481590c42187c2d08f71046216d2286c75f0d1208c419987570a1927c616b8baa8a1b14344f846898ba2166c30e8688979b16045e64bfd8b02082a5e3c471178d2fc616b865f17552f3e15781b91af12f261c68b6497770d84192479f9dde195c2e985210f3d213e23a884e91db00f404d46c9825a134a091ce6b024518362e286b08483171c582417b8ce61832024c049177605ec28784f10482152a0bdcbbb00923aec2bd8153064a0db41b0884f086610fc1e486c902f6147c1fd898706ee23b20bdc9a902f62672427c4ed109d2ef614c8610977701245dd850f0482153a5ddc3c9135e147c5d8c3fb13792eae5d881ca95ab0d0c7654acd807a038c04d4a838a46147c54548fd865a2402422c32d11f91d4e191831d05420922306c2d7160516d619981fe8af719442e2851516090eae1de83b70756389215fc523150505ee32c85590baa16d41c685850ea616f42bd404982f6265c0bd860d057e171432786ff108a012447c83311326265432583c9175521462ea85b51e4a206215fc1530c1a03141928ebb02f60f2415f8995131e148c1fd48338c9e19cc16b865f0c8d1de62ea8a7a8c1b05ec4cd43fb8b6a3c945b143f795fe2b343a24267865e0cb4419417b82f619f42e282671e52054a133c17b0b8a0f243bc817b0b8a0c940a985c7018e009412483c907ee24044d88c5b130d05ee30683fb0c9e099c0bd8b050a262132306c26707f6193c0bd8851109a1bfc306485184ce0fec3278ebb160a21440a98325016a03142198aef00260d8415e8f4d15aa0de45dd85230a3e0afc5434bbb9c5e38a41d48c9c95ab2a7c529851f15a923b62258e2e8ef326cc4d589890ef226e2415c687185214fa3b9c37911750fee13389c086370dec45d426784ce05ec18d864f0ce6183437f877307f61ac23b9c7730c1e310c81547738b1620aa37fc6731cf51836600815287ef11c4326855b0baa195c2da86ff0ea61e4c30683f70d110c6e133864f02f60f24582885102a60c9406380c5086610fc011860f0ee61604289831a90a3146402447738792054c219843f0c1e160436487730e7a2bfa3b9c729088e32b2364c9a7130a26c428f844b0baa395a120c4330481099e133884b04ce05ec0a9843315f62142134c36104d10c6e364823106351bfe2ad84710c9a1cac3a887730dfe23b45dd4bb582b208c41914b638baa195c343470f88e222ea133c2670792193448389af065a2ff226bc32d07c50fde19982cd0395099e1e4826700922fc44d742679d760f240a98325018e0db44db898d135e11c413383f7046213545b184d687ef0dec242871d08a6126c24f8b9f07ee1c3c0ef807f046209f2120c45b02a505ee0bd8bc90ce605cc5ce864d07922ed47778729048226ac5de89c0979305cc024817b173a0f243268989136611c41bd87871dde0f8438d87290936122c37f817907ed23b61188ce28eaf05640ff47138c9a23b22e6c65d0c8d05ee0b983c90e2601243ab85cd066205ec2da89008b9b19341e48787161216e42e68c1d0c1e0fec60747578e2605cc0248cb9194e1c4e0b98153064a008c06280c70c9a0f245e78bc9064a008c0a980c5018e0f2436482310e2505ee198875702f613fc26a8cb10a2230d2671c159059a0c8a65cc33111fd329e32683c9194d32c612088fc979f2f3c11886c982d61b22653c7871dde1c6c3948ca6995b16d412089a8994f05cc2388241134e144422d854b09aa2c1c24346c98d9207fa632c2310e1d2ede5db874498b70cb42514c518a421a1a622c55b0baa2faa621cfe50c2d31060e08b74987b197410548bb8c9a22ea61dc3331ee130de32f8c26981f303c6194c3588b6152a619c5d5137930c616082b901912ec61cd8bb0985311242e6860e8c4700fc05144a386f619341f187870c46128c2dc83f704b62e7a588c36d1621300605a8c00984f162c11d4c1f975e306a2dac55b0baa166a0f1c5b503c530762c08afe981f193c5824c098b722e7a389c6230e252ed64818331176930060638433087e2bbc776860e976b193448189b313120dec04283e309460fda5b1caed16c613241a18bb497db039404e4bb7895212325d5c5d516112bbe2198bec8ef3112c577471393662edc4d8440788de1d6218dc84310920dec38942b78a423b9a0fac36708760cfa0e9c1bd14d50126024831b080e09ec13e82b7057a2eac0fa86c9018a06ac5d081d318111b260b586c883eb072c0ff82dd181e07d218dc77900920c6c60e8c0112c52d8e60f81ab035e2d8c1914c1f839607fc31c81a909a5307616b83390395300633986b1079226bc5eb8c008637012418d83230c622c12241c65715690c6e33986b100923aec0b5802305be2e840e580c706860c6c0118ba1087e3aec4d78483138113ce28f8f70890713cc2414c1b8ab2204a60cc2a90c252c262ac8b08982f14442a74c15886611a2609c6590a463dc2608c0c50685303e007801302d603145d047478a2a0dfc3a34c0d8ea616e457e462f88a2151218ac0c50259012602485190132) (ReplayFast.packedGroup 6 0x17443e483cf124e070426f86590c3d0d5e1688d7f06ad124676c8b7a8597147c16889ce84bb13945df412389be14fc0ac873502462e92026c6730a321834026825d0596254c28f832d136a0f4453981c10c9a243a165c49104ba26cc12e8491009a1ba447f85190ba2147c253865d065a0b2c4c984ed18021ddc088837d188218745fe8c348923097428c804d07a2124428f876e8597147c326869f0ad21e4c1654491926a29c415781c10ba2124422885f884bb1ef428c86730c1a097448289be927707044e5490584ba1ef433985190c1a24ec48249cb89d23b9a49dc51f0c9619cc28c860d065a1a7c3c98b6313751ef628c86730c1a013412e851f07a21ef43b7893a8f7b19cc28c860d009a0f4412e851f0c961ef46d58a7c921f139477347bd8ce61464306804d07a20b4412e851f0c960cb426b869f09fe1e4c5b18a791afe272a23fc4e505a20de46bf8d1a84bb243c23f890308fe147c253890f009a17443de8bf904b90d263b287930bee0d2434647578c961a7c77787930e52111c3ab425d8ba2146412e88f88eaf147c2ac85d10d1a1d5c343490f8a3201341e8851f06021d0c3b7c1c109ca150439b87190e5628b44e5810502b2062a3a1c2d1139e24e2248c32d0eca12443b745698a3e1a7c77787930e52111c34689cb0b3a0ccc3a1425d89da30043bb811106fa310448742558ab217dc12a825d0ad23a0a4e7c5d1121f18742c48bf68ebb0f24157832d0c960f942ba826500fe189c1f08453101a165c1b98e77139d11fe325832d0eb90c06325832d0d3e0f9437985750601013602681590ce61464306847f0a3e243c54886591fb613fc3cc868b0eb62802487c47f009a056428f890f06ae186430d850709fe1e64343868b0ba22c5e1998bf113fd2b5603f8373079239da23fc04d02b219cc28c860d08fe147c48789451fb6070426f8858921f147c35f89430382174448787990a06114474d490f8d1a1d6c48746bf8cb23f6c27f87991fbe1a1c19985d117e2244a30fcb270a8111fe325804d02b219cc28c860d08fd16660918bf0892316dc2cc81fe88ff0cb4777872906ae147c7ed850713ea187c61d8bf086af0cb477787290d3e1e4c28f8fdb0a0e187c7b88687066617445f889f2860307040ffc2af06ae36c46328626833b192c57e41638cb22592026c04d08fe0b5c168896882bb0844113404d88fe0b4437482d70a5619cc28c860d0a3e013419981ff1d960a5c151896d11e62c5c4b7404d88fe0b4428f864b0a321ba416f82d7026214ac339860d02e60c045ef8bdd09d212446b08e1f1aea2b540268163033a0aa403880b3018e0a0435f8e5b08d2175c6db8e5101ba05725eec47f05a2192c5ef851f05ae1ba4322852b0ce6146430684f50e8e124456a80b31d3225bc2e8868d0f261d44741823103fe0aa465d81511b7912465ef852b018602c406282c708d217945ee849112092f7628f832d162e1e3c62d4b178ba20abc6fe449188a2329a23fc47f0cd2124432f817112d1124623f851903160c74191839b0ea600843278e410226397c4b4447f8a321d4c339860d08fe0634327802103160044334849102e22c5c20786fe89332f7474144918a320c74339860d08fe0634327885f066619a429586650cfe3ae420785df0c96147c5ef811f1b9111fe18e851903161d4c012802108fe123c31b849106460e6c24c8e5f8672397a24cc753004a14641fa80b1018a11a45d0849908213a0e2ac859c9cbf04bc17d4bdf97be32743c74e378baa3e426e4ce371b92159472f485f8ce6217c3a94afd9d4e2bf273fc74706fa310273ec37916f530762288c1c9cf30de43874e778892104a5fcc4510b122be45fc4d7186f2162423883f69a3735c468d4e758b0a1e6a739cc9d1aba2622604cc090f0d1dce27287729cdb140c3a54c6583be05c25dfc3cf06f62dec5df871d02b2127c63283229ccf1a541c24ce386f6338a731c37b0e1d39063398753064600847204e578e521cf2726c6ed005d392e1688673021206143a983231c83009423f81da9c5f192c60d4e29899a133c220852e9c3302d42984ddd818a11926d8c33304621cc24e7c2af065a273a415c7370f2620aa6d5c32d09ca3ba26d1c47b0c8d36860ac89ca9aff05646bf4d9f869a3dc23b4c2af0ed1366e08287829aff19a40b84d7986ea112c2718edb16f535c6396871b16f520ae32c8521105535b62908bf29ad3140c3b64d5d889630726abc3f501622bc21fac32307ea0c72690c2af0bed33be008802119dd27664f2847113b11f3e14b81ca8c3b1d943b187511cd61a1c346861d0f9d32e661488f69303260465c88f89a3f21842ea855b0f9d126e23883cf09c60dd4225848507e2126c38e4d1b88e2141a68cca4f19d639b45564d0d88e239b24e5c4711395342619689069a0732743874cf39d761322677c11d031533ae2388a6e8ebf02dc3af4ce388de22ea5c3cce309c62e1c5344ce399c629ba673c079003a1d4a671c4d9151532e619685b491ef0cb447b48fb865a23ea658c2d1195b044c1554ca78ba2147c72b4c9d865a240a2dac3cf0b692206196888098b73f7c4d1453d865a241229cc1670ea514de29b8e190a7a365229bc5390a6e3642621cd931c2e14ec70f4c4185ba0b7c013418f80f201dc0c743159d76054c18a84d2986b114470749d993b2)) (q (ReplayFast.packedGroup 6 0xd223b7c9390f7a29921fbc6730092144c306876f0f1e0fdc32a861d128a38dc3ae43f78ede11c41bc8baf07ed1ef619687628f1f35c43b7477786f216241fb476f8ce60124289860d0c961dbc734876314cd1dbe3b786550ba21d7449887738a12298a3aec5230ee61a1c0ac87930eba0c8a3b7c64f1c8205642e887730ede24c23b9c6590a4611cc40086868eaf02d429947438f1e2f4a397c5d10edd1c9e283872d0e3639f227fc45316a50c6e53f8a5d065a0c6a26bc50709fe135a2cdc47108e629a2284c5830b9e096222ec45d08aa032212ac5170625012612a80490a1226da2bdce7f05d11426168874284ab012412a872705a226ba12ac2550e4e0b4402489c0862b2ee418a447f8b361cbc28442558e4e0b44024890708fe147c12a898d079e2ec212ac57b13861d5c2e8858904a91dbe2c482588ec7148c3b142658ba20abc13286868ec711cc1f18c1309fe0ccc60285068eb70df417447278eb601243a189ae895b1c9c256475d84621d44741475b80921d0c325851f120e0cb449d4743995a11fa395c32d128d14e60f381ef004d11fe024847f0a720b444db4539809211fc53a864d156e2554196869f1dde1e4c2238c0f156911fe024853908fe26ba29cc47f0092241c024847f0a721afe16b89708a73012423f89c10d7e0cb43258eef0e523684024847f0ab2192c1968eef088e0c8c1188c330b3911fe16886530d7e012423f8aad19d605c40ef866902b214e45578569149e346472b8b9e8a73012429c8aac8e0b171420d46f386f62edc5cf447f8d7e147c23f46bf809229bc49e832d0c96147c49d461d865a39e212cc64b04aa1a7c7778c1b0eca111c2fb82531d05095612a87650e7e1d4451782591d05186e6068e828b6f192c60445698b8a1bfa1fdc64b09fe0f8c196889284bb19245cf414f8c922032024c049029e0fec16b856904ba29aa2b4c14f00920fec16b8949065a2a7c3268eef088e347c54e43fb829e01244fb436f95a21d8a12eccad134d053e024825d029e26aa0ffc3330a19053e12e8049129a192c19681ff149a3bbc394814f14da0f441b78a8702b20a5623985230a0d053e325832d0f0e1c6c238837b0e1e053c24541ff85a232b412e80490ce614643068aab129a0cb4168864b14da11c434f83e10f0e1bcc025871b03fe0aac0828155090d09762b4829507f60124422825d108a197432585b712522e5c499870f179a2bf22dbc8451322128c4c14569852a0fec02482d107a216dc4948569126516de168865d0c960cb475c81df183d15a62738bbe852b0fec02486730a32183414a83cd135a15a44c845b589da082a2ccc64b0eba2c2214ac6730a3218341fd804907a20a5416886730a32183432585991dde111c68f8aa68b333194325858918350a5614a832d129e15a623885398b120de427383f68a1b1964239852310021a2a1fdc04907f621142868bf10666192c609899c8a1b01241fd8966894f008429c42658ab21e4c3cb873f0b6e1d44350880d04ca166c56a85f887f7192c024864f05a2129c286851707f615a432f8e4b055515a619682d11afe2762286c2d1195a129c168864b00920fec19685690cbe3ae40ef8c1b0b0214321fdc92907f624ca2b4c04905a2129c3258673065a1ac44ec81591aad129e1688cad009215a425389108ad30b44327865f17e20ce47208eb90556059c021812f05f6021c10b850d89ea082a253c0490a3219cc3068519065a0b4432584d707c23bbc27f849f1cd627e475c81df0eba14321fdc93f09b62efa1b7c5170226062a14ac32d1265048e382868a809b14643064049809a048c0248295130a26cc28f83cf07f626c214ac29507a20dbc6ae864d0c3629c41e781c115d21cac22587371d350dbe51c84e90a3e07043268ee6852b0cb447f892b12a20f4424d893480930134091852b052a0dbc28f8985094e26cc1e78c29181601244da44a78d3e16d43c98a8f162e3f7a1b7c04d02460a5429582d10a3e129c2b4864d06de32b4538436f879e0fec605832506da0dbc41989fc8ad3013409182950a3e15a4253c2d11486070426f8ee70c9a32b451c44918a3a07042cc42cb865a23fa14ac123009a0cb4495861d12a1048e026864b02460a5416584910b6a39ca248c98904ba192c4c084710ee50b2e24888f6852b192c16584910b6a26843258eef0e521a7c3c98fdf1cca0ccc14a8bf10aae2812248c51f065a32741e783fb12010b2e28f864b11ee1a7c3c982cb16c6261a14aceef0e521a7c3c986591fbe3f6c14a833302b22fea12ec65d0c96145c2768c0104160dcc2c08afc8247048c026849107a2147c253851f05a2192c6ae832d04ba35e449c425d8a3e0f3c1fd825d126d129e32581c109d23b9c2a0832d0e6e249438c8e7c89470f3c25144918c96124428f81c10ad20cb430e894309be150425389128c3b070428f83cf07f625042ccc4df10b239922b4c1c10a3e3b9c26a84df0b6a3bac4f944918a3e0704248892709be150448584a78b321cd2248c1c1065a3b9c26f8a47117a30dc4eb4357842e08ea180c043010d048e02681230602240c325851f065a1a7c3c98bf313710c0665c8756859729144ef875b1fbd048e325804d02460f4428f83010e860b2c496844f06f6070427284911d35048e026851f06ae129c4968943089e048c35f44a78a3e) (q (ReplayFast.packedGroup 6 0x198432282f68a970cd44e444a7866a129a26bc34b069a3622264c33513a512b6095877c894f148c50c446d8a261ac222ac0f701f2191a1fbc5190df10c160e4830487e30cd45e9434980aa02f41a082f485bf170c3c44163802e1354024851304b2005c26a816306920b7c22a8eeb09c22a621a4c01709aa058c16f845505ae192c1f883f71dd60d2222ac65105ae339c024851308a90fde024801709aa0b7c328816305ae339c28983f708ab11d4330885f16660594344833713e10fde00b81630e5e0fdc2708a9a87ef2f5400b43f185be058c16b8cac85bf005c16f8162869334241f842df89aa012477582d719ce144c38682dd0cc227c419c83370d110b7627384a6852b2a0426d8a9a82c7005c26a80490a26058c12cc45b0aa5058e12c8971002e135402485130ce61ac40b18be70a2618dc14a830282c7058c12c801709ce23e20b1c0490a2619cc358801709aa0d2456982dd00922b4c0b142dd8c8a0b7416f874706060df42048eab0a9612b429941638c9e18340b1434980922b4c12c801709ce265c27083f684b3005c658845504b2139c1a4445589aa0124236845505a2194c28981630a9a059429944a789c229a2236c0490a26154a0a7c93d09b6251a052cd4f1672313204ac4cf0db6132200bc46d012a005c31c82d70c61005e0a786510092005c2b480950a2619cc0528ac308ea044418184a70cc2399a253c46d0ce6053c3288017009215a40528ac30222144c04a8475060625c432e8e66814b005c04a80490a2615342a984ad08b214ca00bc09508da053c32880490a2619cc0528d09094e0b5c673801708ea1984581830310be2ccc34a856102ca076c0e583370d12270432584d68d1311742a94017802e053c2e586510ce60124343c5130cfd005e02480a5094e025400b860d82ca183200bc2d719ce0124289831d0ea60c8c762818d06720cdc00b87f508ba15442208b210d0d1836289860d0c391a1e2c6866689af270c344898c894f11b44b880a5812a166c04a8eeb0092144c33986b10b9602540a780a518020a562048552814b01240a785130ce61ac404a85cb0ca2058c30e81650c1902562368049029e13ac2788651012a15a414a82d70c96342405286868737196432b8a94814b269429189a5014a263204ac14f0092194428986730b321afc0a7804909e211b428980950f9a135a04ac049012a053c27584a7063a072c0b2839b025e0bd414a46bf829e0124278846d0d7e01240a784f1012a0c74275810b02ca04bc0e5839b08da0bd44b84727816602c41a1409588da02540a7804909e21afa343c76315310fc63b18946812b339c0a7804909e211b432885130ce619fc2e58095052a0ce419b83f106461c3422e868705d2103c37d470d904e208c39787c48d0f13ac289849703062bec7ba841287e30ccc02484f10ca208c418c885f0caa270424c85d10baa2afa14ac14f009213c4236897082c70124289867307ea1d7c0b140958ce60124289814f0ca219fc2e584a709e213ac236863708ee123c343815902ca04bc4b88191052a025428d85331d560bec10283f08d0f0124289818a8c633b4c4b8461d8a2615322cdc6391da515ee1af81a68a0f1164230880489af19140c7857a894708b4347822888db32c40a743fb8b0a2afa1f8c46d07f6141a1efc5391d710c6e23d8b1306e1058e14a818c829f053c0b1831b0c6215a4168899b1a120f7a18dc14f02c60c6a1efc98d1382128c483431b85a2266c4e08d7113850a56289867f081a2bea0b1c04915a60b4414a8163131226844cb8c9d19c5058e16882d7059a192c2ac831b08e2058c1bc83de852b0fc41688295132d0fc6318856905a20c6c23883790eee14f4387431b85ae0b444b141ff8b9e2faa0a7c1ff09ae09641f8814f12be11c418d414f87e207fc26b8259177e0de40a781df1d7226322ccc5cb0cfd0fc60ff84d704b201242538a7f147e0f3c2cc844906ee0fc438685b90ee620322ccca3f14fe0f3c2898afb0aa6149c7f7815307020ddc6ce813d1a99135e0ff82590692135c30e895e89af0d2426b85c50ce62d0c2cc414f829e2dea26bc4d7069116666848e7889af18746b88960869329fc49e86730e5e2a042e28b4313350a561bc8d0284b32b4c02441ff84b207fc14a859b0c960d245df831b12bd0d2649787bd14910a563258a690f7a24f20ffc64b069205640ff82950ede135c4a18a45065a398a26bc4710c96148c283872d0e362dec1bd84d6852b07fc1a4816502b2129c097859913d60de45bd87170e520a5430e894283ff1a1c0ff898f177e23dc73c41ff8692056423985230e4e07fa26bc8f70ec507fe26b81ff17e1135e29184730c96135a343c34902ca0564253812f0b321a1c4f18bbf0c3a249a343c64b0a4611cc39384730a46135e26b890c8b33197c5f8833704763ae442b82fa8693012428986690ea63ae4677425986920962256c1650ebd099632c84ad0d0d0966325825912be1ef454c425984b219cc2e28b43134a3424325876284b3192c024851304ca166c12c89610f7a2a6a12cc5d104b219643ae4259928e1cac2cc88bb0aca0962132c0490a2629a449e8a810cb20cb429182650ee7077c75c899a8c1b14cc22a855287ef1dcc533434987ee192c33980490a2618343b7861d12ba250c4ab858906f2148c3b185d30f16) (ReplayFast.packedGroup 6 0x17643e983990b260c5c3a94ad786aa3302563c68519952a1602885ed0bde334c664829b0349291e2618a138d0a335a4e6c5c515e124464888c9b075238b2488c39d074632ba45cceb90f0621a60218118903721a451c898714251ea62e382bd1671178619a89cc895f12e42578646841f1784107415782ae31ac0a08d2e82af055c3d44817902e096c1298ce0902f337412b8d368bc31784117480f898e191a3fec7470ef51fae095866109991f9e28c84108fc705440a08d288fc32e6455a403b80763d323e8c361070d165619785948f970c8c0d581ca8f8307040dc882e8f6b2b5c5428b2a8eab0ea41ce8c9e8dc3357c09e8db2837b0ecc71f417f837a05fa0c7c1130a2e063a285c07700f622e2223c75502fd0cee09782f883131e343fc880b00ee01e44a483270312145c08288030c9a1faa130c64b161105f62e48e7a80a3014400f800d003a006c58a4085866a2742028c051148e0212028c0510fc2206c05c80b70f1a0cec00e8211017601f403c85810f961f0411d865d15ba14cc2f4817d0a0237320fbc2610466111c3704085810a2042028c0510a1607dc41080510a16206c0fbc5810172291c02d800d003a0844116822b03ee1ed23e5c3350fa11f066b985731add1ed652387cb0b0e1f9a3d3c581075e2dba368c65f0415142e28587ba8acb2dc430b450b948e1e9a146c573195505e659f8ac680a305e402842018a1608ea0bcc0ad0da103c66618565199902162c2882080a301440428a471041021602885810b0a2c94408408385ae2442028c7b50b0205e4028857304762082028c0b9003a084405d80b700f601e46398c5d00a217a45628643172631d4100830d0fa1014605c801d042201f463d842700ee30ac03c8c5d00f631cc02880b7101e31fc2b7881705ca0b8c2e185c10c861f043fe8b9301e20214041828d18e903c603c8c5d016e006c078812d188d05e631a81790fc62b1605d80b900fa01ec56241798172007410880bb00f6164c2f48179101e15cc3f0480f98e6165c63f417981720074108807d02f21f823c6c07b00f21e323dac7b5101e206e2c28810901f160411d80bb0172007456e865f0bd20844655857118f11ed6410880f0f6a162440d8c370fc12ce60f58278946b162451a4af995f22dda1ffc3ff01ca10cc233494b9296159a59ac55713b911fe1e7847e96670aec13f46f18ca21bc2597c4b302d92c9e32882f705f606bc3c48b03025d2c5e3258ea684c30ca41304b01807a028a485c2d31d711dde3bb8026835b06b448541ff8b0e07fa57ec51302d5038633e827a806b00d40704aef90b20d840004aed9586143c275804506052ba659a846f1d9d0ba628b82e8952b2a5426d8a7a95cb0a8c1274ad5886a068a568c58b0cdd05f60bc8dd91c7615e4727417982f237542b78dda82f315cc2b88e3c82eb05f40bc817519e905f6676817d1ad52b1e6678d1702ee3442556c8e50b1223c254fc13d02a2055462944038ca2100a54dc1db048d2a661b28384819f033c0554a9781d6119a548c0b1018a119a19fc433067d2a3e0d88132950b052456b8b2e90e701cc0388ce88a6f170c236429f838221ca104c5371885075e0eb829f041106a607d81a8823b00dc08e4a7981d608647a64a679642089a532c0f30261147628e854094c71c8c1b98b66948f16045924a4582261e0a521c1df0dc528d62268377143317d4570856693e7176c19049eb866607e417b49e3893a1e5a4efc6a10ace2d941ce85f493b32f4c7b58b5293af056c1144311952e0c424e9cea519e508fe122823f00910776125824703ba0ac20fbc2bd03ed1c0e38c8702939f11bc25549cb874638c20fdc6a115c9071602b80550c8618d417d4005838a00140fd471f8cae1c7a4c1c65d13050fde04c83f6882b192c7734413882a19f420949c98c961a7a4c3c1b90d81260e277820a930307ac75c495d808a0e0a4a9c1df0ad91b062388107090e1b040bf45e5816602d42f24951818603142f2494980f201dc0c6494580ee01f420c47bd96ba326c3de8cb6928704a426788050999250609482fa8eef1d1c3bb40e181c2027a26bc4d71bde0d546c9493f8c8618d417c493b83660d023fbc191031a03d43fb4939808a047249bc47b06e124c63308da2925b0c3c54c42618466098247ac32711e924ae1e78850911f03bc44780cc925319cc34349279d5e244e29784d2922301e403d8322921f1d7430a48f780fa23da486c52f171e242e0d9831c920b24146f08cff04b6370a482c90504a6097c67e490599f6095c6e04903852e091a480c0b11bb906a60d4812e911f3ccc447825701b107460e8824c91ff06a407d812c91ef0d84013485f818e091a42ccba90001215e32282aa904f0bec17b81af025d1d5e058875690470a947b6480588823aba400c2cf05f91fd61678b0085fb0bf417a47c5990a37cc1d18df48f7b0e84652459d95de054a223c4470b391e3e1af87628f170cd450f478985f61df607f86468eef1984542477386161774123476f8212009a3b1c2d305aa009a3a3c2d90e8d0d2602b80bf06911d7e25e84b10c8d1d7605980b50bd11d1e16d80268e5f17a430a472d854e3db2395c4e709d229ba386c4650c251be651a85d514611afe330847d05b6191a344c4730a463b5a085c5171c42009c08583128c630264563460d95da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b406e8cd30072336c0038435034a0a6c15c846919961a1466b854701b5001e56b8cc9161203f466c80511982001c2ec829b069a332a003cccf15ae332410f8cc30432331458480fd19b20144029806d01ba334c01c8cdb0ae22c6c36a8701000e10cc21b8cd119ae0d7433684a500e101b656b8cc90432331407e8cd900a601b420f829319a6336c15980fe80db03f466c805116122b5c664805300da336c01c82b301fe334a036c0fd19b201445848ad7199203c42ec841d04323314027821f198633042b88b1b168e01b47c5819b19ae10dc0cb844119a62cac66a406d99b201b466240f195ae332410c8cc501fa33646608281053a0a6c14b8cdb1996331c2b8819900e603c406d40fb81f6334c66780fd19b2040e0fe831681f7330429a80fd19b203ec07fc3a7199d03f656b833e81f733040038b09025e12ec06dc15519a9032e0c082b080e304bc65e403981d62c72019c5b115c9001e660853500462bdc57a80fb01fa03fc65f803319b6001c667819f19ae0a1418c4007800e00cc66d82a7198a0a8c66383dd000e00cc66d82a7198a013c07d8cbf0552332c1518cc7061a072414e8cc901b6040c06380710072008c3668b470d2e3e2c11e84270b260d12019c13f0d9a001c0658cc90532331414b8cc7006619d4667413f81f632fc00380cb19920a6c6658297198e0c3414c8cc50392031c01c80230d2e08f42c985970689032e00380cb198a0a94665834f1981032e06d80cb19ae10c408180fb197e01c401c8033199e15e42054033800e031c01940cb804604fc212842f19a6032c667413f809e036c081800701f632fc038803900461ee434e813f1996040c07d8cbf00e2001c06380230d720a1a09fc0c70542331c0e48b190d72333a081c0fb05de32fa065c4c3072d001e08180070066333a003c00719b6006c00a8b0902060324065813f198a03ec65f80390af210bc66081950609001e00d80151612040c06480cb027e331402780fb197e01c407f80fd0072008c57b8af5071e164c00382370c8e16bc66381c907ba1b345a386971f16058411e400782062bd457b8b0901f603f407f800719960e3c1788cd1197e140466b84c50d050bc62d685b105e2191a1c7c103000e3ffc665434597423342182c07108150bc61788b9285df06546604103801e0bbc21d8433199e334c05a810285df03ec65f80b5001e33442808cd7088210dc6678cd302070ea43be400781f632fc0038103088a10fc18c8cd68207008c0038305020603ec65f813f198a03f407f801b002a2c2406482370bd2013c5848af715ea164c1a286470b5e0bba1a2c4c50a650c16003810301f632fc09f8cc5004603f407f801b002a2c24064823719ae0c1418cc50119a10c1665f8ba1009e164c2d882ef860a331a11bcaf715ea08dc66b842d0852333c668828597562cbc407423796122bdc57a819f199e10846698237084e334211bc5e708be11845858647098a14c20cfc4c31755040e00a801b1612032c06e80c90872334a003c01500362c2466d80070196037408180c8800f336c07d8cbf033e04fc662804f00e200e414287b91f161a747c382ef094a291c6678579071e001c11b42ef942604fc66280fb197e01c40cf828500461aec143cccf0af22e42142c0fd01f6008c2188425085e335c6698ccf097e0e5a09fc28505de2bc2081ccd3086e284a01cc0210502040c1088103050200847b6803919920a1c09f4039961200e2142c021042100e610d821919b2309401c83c119a504fe66585771981040e1408015003600845848cc505260a141458cdb1992331c1a28103049204fc2f14103998a0a2c663829119961e2418c8023003600540078c41068a0a4c66d802115ee2bd42d78b3919ae1a0c23e8bef098a040a59cccc50516331c1498cdb0b6233441488ccb16721e266628b090522332c1458ff9198d0d16662828b198e0a44665829319b60a040108b0915ee2bd459f8345049e0b6c66085af0f120bc429a4b3f8526336c21f8cd1088a335c1458cc70522332c59cc3190a0232fa20fc29319b62c2421c841e965f10fc2d68ba08567110c584829d0bb2003402882b319b12cae1d28cce963b0a747d742ed85da154a144cb0905020a242ec8cc881bb03746604b09998214d40d78af199960d346604a7983b6093a176c67d0c2d0a3e06280b108d1036e06d8cc085072c2461240f1885e10c42158ccf19ae2cbc668403980a20a0c66382810b0206946678039075e309201cc21903ae00e4078428385060a3c6648cdb01d610e443240f195e232f201cc2191dfa33641768a79007203c4173889e961305446604af1827a3302050c0a100263d3256eccdb0dca004c74c47d3876633323bece9918491abe07e877c8d0706cc29940a181423aba2ecc05301ce03222bbc2ef0a6b04f465e441f850a0a2c6648535198d101656b8cc8832f064c0cb8195197a32fc25b80fb025d01ae660839d199a0e9c66c806b06aa33221fcc0b5004a3aba19fcb1d19910c5e1d08ccc80e701cc5ac424b87f20cfa001c0db0336000a0e1c24b198e295c36a841f03861762125c1b3063233040cb8f191979070e2c985971d763342001c5ef0ae20a140e1807300e2000c6638cbf0d5e08dc18c82a104a21b54125841f0b2617620e1c285009e1a0c3dc8577038607242028251198e) (ReplayFast.packedGroup 6 0x15c02a82f5075a07144198340902f1f8c59e480f8b8e1daa3fac4fb01f51fae2e785f48fa7155c2c185668f73192c5e147b191ca161447545d78bae32cc4e58e428d5710a471145f385620c2c1518a9a8baf2d2c2eb8ca88bdb388c70a85971bcd005601180150f061aac371435b8bda17cc6fd40df81be0d6a0dec3a103791eb671a8e47073a394a3c7ce451ca20e9c72c4215842a3c123c4c13d1b151df605b878d06811dde325864d14e91dce49887768edb2a8c55c87c9156d1d6e1a683551a750c6656c831919ca0fbc6ad47599b7e36b42bc8d808eab077c4ec4747865e210a230c4610c251cee0a0813918711c8e685814b18951a6612186988e0707ac13847018cd62aaa37fc31f1e3e0bda336c66d1d3d1bc63bf878306791b564aa896113b2256a366cb2d1bbd17be72a85ef1bed1b0e19e8c4107e91aee07584688d73191423b84790a721cea353c37b176e2b3a351c417171210421e2c4d91d821c0c1e2469d8b0a155c5d6468b8cae147c345469b89d2139c4c846979d5e134a349ced90f211a3675784ac8b2b11442ca46838a521faa33ac34105363062336c805168918ee05c86318e8e18c20f6c33510a507960f281ed004d18c63308f270ff905a623a81688c5b39ac40c461f8c3e361c2f78db48c3f17cc2f68d8a8c3b2e045c285ed16f1183655784e51501181622d86168957086c5e08276820304040b7447388e6148c25544bf87e612fa11ec5870479178e32c8c508baf0e9c3aa45b5831e1ba221dc50f0875109e316842680db03ac03645b18a2a1d6a2d6cf49111d14de338853680df01bc439459388ea2bb22bbcbdb000219c475d443d887a243229ac5bf0ee514c6007869a8a5b194c3fa442d80863b7a0ddc013004606ec09643ad8c6e2e9a0aac15512220eb41d2839f193105560aa842d07720ec4651442d9c4a0efc64a415582aa389a213c6350c8618ec144411b938226e421689bf0b0e046c4d58451084e174c2fa811b135639b43b64501871607e430644c58cba16d2261c5c70de112fe2618048885b12fc216823a8987172437f442789c22f444d0415f8ba60dba08dc15f1382046c28d8ad31da6268426a84f1132e26cc3d689b882bf270432e89a10236146c0af89bf1372161c1c68427136512fe32f896c888f19343ac443b89e20c4a21bc43b17d1046e4e0811b086e13c44cb815f137e26cc1bc81031371046e0af861d109a153428789970236041c273844683c7078c35344a58b922c12223c9bf1372177c2e98d22886f112421b8c17131110de0af844d137d057e2238673094a10dc4e084e702be26241ba864d088e12943278929109a2e74083852c894b171c4d98c9d02be12944c44447888e25ea252c42f1371111e0af8989064e26e44d9842f8c9616142ab8ea71759057e4e0842f08b614442e28afb02be1ac221dc6490acd10de201899688630dd45bd415f909a19cc349815f12f510be4e08ad3134210bc278899708de135428d89b91dae1c8c38c8be9136509662888258885f19bc216c58b114505560aa8e3e8817102c0ad81ca885310a455f85d5158110a62e885d31579109e2ab8bf313c62d92212c30b05620a8c2f3436f86de17d2081c5d30205108627484e709c2298220fc5150605097e12f881719bd107626780f30129102e1528210880b06ac1a143fb8b363ae21fcc4f10cdd0e5e2e9839687e7170437f43dd86f20ddc51e43979e021a321c7c4b7151d0d760ca85611d92004408b434f865a0c9c41a4199887a06621a2c0590f1d0cfe64c83eb192d0c6656c8d4c861b0c3418c88be84bf01fc40b8d3504be34e2195c0110042046218cc37510c50c5e02286a2861b0de4431430580821a8a178cd7719e2096c6be42ef831a00f40c542b381f22fd2150c32b088d0a4e01e8bec813b00f404e428b85aa04c2144c6ed034d0a1e329876310b2191a142c51f0c3d0a0e2df85c3058d0a062c3858911bd08f62c288e2846f2d6c55c8b5b07f508660128247049a0a8c5c641fd8b8e27320fbc021001e07ca0e6c5c3048609f20e4c5c51cdd070e33883f2837f177436141a586fe2df20cfc2cf1d721dec0f88129004d066e2e4827e83330d845d041978a1e154a0cac0230026045a0b0c1611a620504636416182a204f462a415781863db20aac911076a329209fc5c70b92119a081c5830aae286207fc5bf15320ac2039c28b00e503f60758e9081f72a7c0ab40f18ce63f0c1a040dd86e6254a06dc1f1022a0b9a053c0e5013502862e4863080e3173c2ad81f680db0a7430282c680d73aec209403b8bbe179c21f830a80731bb47574007852e1ec2001c28301f603f466c800319b6001c0748cd308863abc1af87d2800f2b74001c0fd19b2000c2b78ccf0ae23314003803901660fe47b6403981fa336400380030ade333c2b880a11989000e01c8cd301fa33640018103199d00e6001806b199d000e00380fd19b2000c05a843519a600ec3e9400381fa33640288b090006331456b8cc901ce2192001c03919ae2b1c21880fd19b201446608b090006332414d85d8807303f466c8051051233045848039014e06640ca8ccb197e2a140e14039880a03f466c80510512014c58480e7039a1764663829b1996295c36686970392330419a823d0bae06fc039400781fa33640288cc100a62c2456b8cc901ce)) (q (ReplayFast.packedGroup 6 0x9c2596c5870b1227f2595ccf9075233da594cb5d16ad2c8e2918a92963b1a3c74c811504e12a2e24b81a586fa0692270c4e909c22a2a58dcfa31e0a09c258cc46302a90d6e1ad8e5d1bf217c47294a1b8a3e286a584c64306e125667b98958820f041c5444aff943a08cc49a4a8986f22edc57f4a87846624f250dc523151124ce4998a6b0102286a53bceb90556010c74b4a6d93b229da26ec4dd09c6136454344dd89ba29b2582c0b503452bde02286a90046046248fc91f04e12bd632683e108a60de42b3862111750f1622683c495e3160c1f7c5570d4d0f161ba838d078907fe3f581ff14810fa61f483ef1a0d0d2e1a585f695db17442ea8a068def01dc05680b9059209ea090c6f70241223e193888e813b02d404e4add86461f2c03a41a5834a0aaa06ec0dd0e212b6627e8094910b0c9c196888491e70cb44794ad794ee1a7451d4989931204623f5c4510fd52456193832d1229292e2288a4a959f07ac563c5c7057a09e254fc2990421299e329868684f309e413f815b14cd255e55d82af12ad2a6e2ab8bc890e306e443841a58c8a069205ec67301791ee628c87b888e7196423946b9831e1ae22d8c4770b610016027800491730b3c45c41ff8cb607fa438c1c110e1247e02286c6922f044c5b647e5865a0c9c48b425582261f9412a485d865a0c9c48f476f865e0c9c42e40918b92024459942b586ee28ea13ece1119220e8c70440978b9207ac381898105a601543638097049f09fc127827c80ab1dbc02a824f856a093a4eac37913a928461bc83771421037606e80528efb02e43be4a99831e101c1be8052950b214c29c8270834b0b4c42981a50ec5298626a8553170d17be19a85ec86b70d6c2f748f9865a23e252bc449014125f6193897c94a301244904a478092246a23cc13114ca11e45cd49e394ca03ea0dac33d0369247628f82be847f2e943988165047e0322107c20f0459211e1968327123920e628f884690530cbc196882887db0cbc1968838846b05c416883ec807f00fc11a412182420aaa203c9e303de079c2034a1994260b9c08782b30839284e32282d50129278e75c8271021e1d8a4ebc1b3035e132a203c763080e0aaa47ac32d11e9101616881710e4a1014334472585a205c439281ca8f9f0a6c3e748699d720aac0fb8868939b1ea40f582bd13ad1d5e3ab854e8ffb14a43fe47a78f4e2d2464a83b31945272e3b1885305552486193832d1241246e193832d123526fe05a82c693731edc4e249b3853a08b24d5c4550231262e4c583cf02351a0e23a84eb0d0526860bc83af074e2ca461f472d9eda1cb45de4235813608d448749438cc2250a14fc1b9053d265e22f8457019126267648454906f0cb419788368f4319cc3d0497b864e25da4bcc32d064e24743a7897892e73f1455846bf9d921afa4b6c0490aba002a324c6490ad5254e1a685409297009400981f2926306a417a49298632294248cc2a70945244623a84d2921b3dc427982be83bb077417248f7816202d429748e38162386246fcb510b59228e1938972911f0cb448c4853822a214a3e6c2d70f9a0c72182c411060a105a1a7c32f069d21ce33e85490c1d2196203878282d3164c0b448638b2613ac0b4c38502d121662998afa90a70434013484d866a148409148438a721b8a134c45b00aa02841348b36906b0b4475c81ef0cd21dfc40ec0f5023118162e286048ffb143c3fe480789d605a23fec4eb0a991dce2e28b428d8b08cc24c45058a222c3a261c4950555076e0ed824c85ff0b5c26181cb063a21ec28282fe817b130c328851701790fb63b98668867f2a442a743198632050419f83ed07d20fbc617422984561b1411447e991fe062a3f2c11310ad1e9659086fa8f0b2bec06480e50df506ae0d587a515f610344e2477382d601d40fb87848017002c3b9442d801610b235cc00b0d71079600581e48c63002c318463b801618ea361c00b0d851f760058c30833f002c0cf42b380160aca143c00b050d06fe00581be8fb7002c3fe47d9801623da085c00b02151d8e005876288bb002c22e45078016141a29cc00b0a711f5e0058ea28193002c06440278016009a3eac00b1c41184e1108612802f144c5aa81c3002d1f360d482f88f7312941f981628f4b2a4457d47a18ca607223b7c5c9013209f2357c3cf0ee1169e2d3867e86530ca43dc452d8c8e0196005806487bf002c1ef44378a8a35a4707441f86fa107a203c00b021e1dba1d6c0f3025d0d26357812e867f0cfc61642e98746374a0ffc55b03fd071662b81511a65066e09e8c588183050409e8c6e817b070c02440af874636a2040c2330c3501661bc8557086d015e3228b9a80ab02640cd40538226215c174400b80161fa405e80af0016020402c805700aa014c1d681c50a5a0d243bf8807103a0e3427c81130f4206e463381411a5502fe3268406817b02bc005808100ae015405e83ad038a14b402c805500a6201c40e84e1071a32940a08d54817b002c3f440af8f9a002e05e800a8033155c237865b06f2252a005c835018202fc02c87a50b16179c3f280190fba2b4c2e987d709c20e3400584f11c91006606080af08d21f64591400b8fb6016402a80530032002c1c387d506f232540a08d4a906b1f6c11d865d0fba016402a80530b0a1f5c1c68d59028232a205ec0bf017a) (ReplayFast.packedGroup 6 0x5bc14f853516660f6c1ec8367014603b415580030c72240417840ed83ce16fc01181ef0faa194c170866701660b0412380ed041e18045a845358b7e14d415840ff8fb214d407f46678aba19c407d84af092e0dc405283db07b2119214fc55d004619c4329812d018602c4062824701361b6435e818108ca2ccc0aa800305c21d7a07bc00503ce07bc4e5855d00461f54338865301ee0a7c16886470d4a008c09886670046187e09887f4853f079c3ad894f00c2088c07480b3016a091c01181310bce068c52983c9166612444a68587053e187a3adc02302621ed401181310aba19c432982e10c8e1fd4333c52b02c203ec15f8665018103de00281e703de272c01180f705a2199c352c94f016205aa333c00503ce07bc07b82d10efe0b8c33886530faa272c2ae86470cba17c62c688568bb3030c05882c682d705ac1fa42e391fe1a9418e40f79396077c07b82ab068a1ed44a780b3016202d4123852f05c50d164e585b10146118c155834f00461f5409688ff0db602c458e84c7068a12ec18344c7867a213c0da8325916e216a0dac00306e617840f689a11d51000e19e800303da05e207bc9cb0aba008c3ea86710ca60b84323865d046e163407b80c1129e03a405980b5048e179c52987f31666253207bc12d097a131c058828f163a199a002c2711d7203dc3228639000a1b1c01b81b5184e13f44f18c27064a2b620dac00504e21b1c01b81b514ca13d407d41b5800a09c43638037002605c475c82d30c8618e432280f70bb202cc05a81b48bb30c7c096892709a3031c0aec2c702b90c7e06180c5036b091c2f387fa800b3ae413880f702e20b4c429816f022a190c31c86450ce2194c00285bf0be60f6c1ec84d114ca14ac0da87dd0bb202cc2ee8b1d06420c7c11345d9867a0844114858b09f601ba268c6531d721914321863902e219c42df85f309a209c4509849503850bc6096852f1221001675c827101ee05c4169885302de045431c8aef016602c405a8247025a14bc55282e302e20cf400280fb0bb23b4c037c4e109ad00160b88247022a028c0378463067a214c1ac84d5092e08442f381a314a602941e485d9092207840f68009000a2f3a0f0c125027a1d6a092cd851b3217c46c84005869e049c2f0800904be04f40f0864b05e200142178c03024a2902248c9f9092227d257ecd47027a365a171c6430c7224441b385e705c52bbe58e8aef163a3ae4138817105a6190c338865314ca03ec24a84970cfe1704231881501492bbe13881151d720b4c1e68aae957f13240bc4aaf8b1a2cec1144aab945e2d4c55e4aa9990e050469e4aa58c861b643b14aa3958238bc55c42bf857e286a550c24700751b06540887f0d8228da045c08b0001257e54a895e82bf195c0af4a79958a002a045c6710bbe06dc110821f011529ce2ae8b511d56179a36cc3d90db1294e2ae82e2949b192c3268a72945b257c5a98aa3145a29d2512ca7b09ca2aa2511ca2914e50cc643f8abf155e0cc432b84f293cb0dec540495f945229ea15fc51f1072160c15f476d87ae0dc2130ca0d04c21db24a7c68f1d3200dc138427784ee09fc2e18a78929b1b84499813d1b5a0e746d249339aa20e746ac44cf8dda133a492c3191499245e23d8b130c8e104c2ae85ca92270de44f247018c721914489466b86ee0de4492432994e20dd45294081810219ac4a68aa50652288a335c66b151224ca040caa10e0228944a78081155505a627588070d2a05a2433c0b1025a1ed2083c77712be0c3c50f8867020e28aa09bc6790cee19c40008aef169500b600081370b5a2e8c01646b38a3e230a266c55d0c82019427e8942864b13f43638013100a3abc5b684cc8287245c3958142862b0c5401183248a53154c2a8852915f90f0e70b83b51c090ef625785d68773199c35983b787722cbc1e183b7077a32623dec7bd16ba2d84594417982f20efe5ac83a3076a38320bcce0319120ea46ff417588c62de2001c17916620e8c0ba8003077e05dc6874b7987022cba5bbc3b5075237c21dfcd150746345a1dccb2f077e0ee41d88cb2877f327c1df8e3096df19c42df85648c0f181c5b84b6d818a019a397c1c30e5d06ae0d981aa834b063c08981a496772a7c117495f9676257a1ffc28f00460ffc5b4cef703192cbe5978b6907660ed465b4b69995e0eec7294b678a2e14641c04b5999160e746464b33808e01f41b089ca93e705b45ac481582da20540d1885f05c5130e11d84c30cdd0e4e4f983928ae7104c2b94857846e03022b9c31913c102960528b6b166604f45b48c4e851b03042b9828c898718e4261438790ae0c1a185c51508310a8e1c0838706c217045c680230aba0c2c151824702321dfa146c28d18f215bc63f4573818205440a08d2b0ae634925adc3810fb21b625acc81505c500ee01d832096af27544ed4b5186420b9403e8064965f38d471683c11935011602283868ae30e040aa428d8ae20a320e2ca7f06ea2972060c0c103890ba61748b2e9697106c0a94b499b7204f46b14b478046004c08c4b458d8e09c22fbc5cf0bed2cfe21a86ba967b00bc0aa4b3b927a2a244aa4b398dda3aac7264b2f98fa31dc1ce8c7885d30ba41da83a91ba10ba61748dd68f4f32041ce8c828baf1e9c2eb40a582822cbc0524b3396760292597c3b50746354a023c045008e))) (q (q (ReplayFast.packedGroup 6 0x28c04d8f0f0b8a117c09684111d760292016c4950242079c0f789cb0052194c0168b8b019a1ad436780cf067a0aea067c023025a030c10740cd867a02a406780d1019a05dc0f6402d8242079c0f789cb005200140168061929e0184111890e805b125c1708023067a194c12880a506ce0dac01684af09f6162c15dc0d505231b0c0604251892e0cf409884bb079a2afa090c33d005200141388eb915d6045424b84950c721d8c6138251129e2c8407480b10e0a04b409084c904c20a441b3885b13c220ec15d429190b60a441ce82bb90aa3402148cd8f027a350213fcafd04c20e9c1d98dfe84c3350c09e8d9084a33ae431c8c2704e2125c16986430c7e125424781150ca608041288acd0136097e0a3822684a313ec19e87050992094406a42018d6a1b3c1174029800a00a40f0c2d10efe101408680c302d500a6002802903be079c0f787d51396008c0f0894f044603a4058812d0402107c1a7866f04c108060f0894f016200a40f381ef1396008c096800501d208541118b2103be0d3c12f85b10402098611b86e11cc22a8a12fc023016204b42f280b503be0d3c32982e1092e097c13088e303460cf413f81270d860d343ac42618c6a13b425c893708520f24130425f804604b419e8137069e1bb429782f104be09fe57e82bf04fd078601481e703de272c01187d503c20a4415583070c720d7c3da809502610a460f381ef0faa0cf417080fb0046194c098812d0186031414785d91e1e04dc107858d0cba1bb434b41e18052079c0f781e103be0d3c19e80d504bf178409386c304a7155c35241e19396008c0ef833d0ca604c409684ed068a12f4062828f1e1e3eec1708495026e245c33f402984e23ae408a863905a600a40f0894f016608441148ed30b19078607d806702bb030c058815c80533ae400282d315d62a141388115092e00a44a780b1025a2c8431f86530c8a18e40ed80e701d20b4c321833d0bca02d405982110452163427688e303460dc41e481e10012049c248825f027a174c3c48d8304a635ea0f0c1e1143609fe6a2813d1b2900a675c82d315d600a4542425189760c541b8414781660842014c2711d7200a424b82d3022a051c1138aaf042213b405980c708d2068c05241478c8a00a424b82d30c86045407680a5155e13b40d180c7137d03b62318b3f0eda1aea027c33d02c203540608a1b0b121782014c497067a299403384ed09760a3c55f40058ce20014128898103d61c0c2e186450c72190c16881bb159e03b4363891f002600a401e827f0576013c07d8a6500ce051c20e40cb8786323a027c4f5009e032c0c98e9104ef1bac26941938826060405240cb88c6029437280ca80bb0cf40b080c100ba035606a8151027a312a06acd270282318a02ec5e10b120f743f186851941013e27e84f5096e12ec0338193051e09dc1f3867b04360cf40bc82e9009e0a441a68b6b16562d3402e852501a909de033828f09ea12ec0b7c33d02f217841a68b6b169e0ddc5ab40ed800a2604168864505a61c0c08a89cb0ce207ac31c81bb05aa190c2e180ed02de04c407d41bb8ca6253c59080e7016609da0b7c41d06ce03de1c8842481db001438185c30ce212543b5400581da05bc1518ad101da05bc151800503de03dc2cd82ab023203d453b86f50e5606ec151c4f509fa1974613416f800a07bc07b859b055603b408c80f514ee17040f382a30c3e05bc37a81ef023203e401181dd0d2e199c35e46978cba10720b7c0ed0e5600140f381ef054603dc2cd82ab14ee05bc30fc11901f203d401185c109ea13f432e869703ba134c74588f70d1e02922cdc2d10ec6086455240f781da03dc2cd85f38b1619ea2cdc0f701da00140f784630be6187c2cd81a70d791bd61fa80b10d1e03ea35ec42103de079c1518155129e088c471878f057e1eb22cdc0230232166c155461f81ee1f0c2f9c00508c603dc0f780a301da079c15186710ca613d432e85f30c3e1d8c01382ab08fa03d422a85550d7a1a5e1fa80c5035a1a5a35ec46303de028c0ef833d0d7a253c11180b51d5e253436186f50de221c237acd91074e363a378c5890b0a281a361c1270b0a178235ec34f09aa118c0528eaf0302031c05a82c7041e1604352831910351a96325881283bb3abc3728181018e077230fc1ef004604643da8617844619ea2f9c4f511fe29dc29884bb05a20b8409680b10d1e000a07bc00503de079c07682a309fa1cac07b85bf0be6187c30b8763004e0aac07a872b09fa06ec1fa80b1018a24043478b3c83770cf40dd46178046046430b461f800a07bc07684fd01ee16fc2f9872b03ce187c3b18027055603d40dd86c3028e275a333cb8b01f506ee0dd80fa8c3f008c2ae811905561dfc31c853506ce284a2f9c6710ca629dc29886450c72190c16887630262284c1b385f281ef001407681ef03ce0a8c23180f70e5613f40b746178de2130e3da81bb80c2135a0b7c2370b1a2d2207bc4fd14ee1d8c2c681bb076d03b600280f70b7e03b44a78061044603a430b40ed8ce203dc2df84c3000a07bc0f389cb0aba1f5432980ed05a2191c0b7866281db19c407b85bf098600140f381ef1396008c076861e89871ac42c584c289e719c437a416f8efe0b44329816e853f192c279416f804605ac05882e30ccd03b607b800503ce07bc4e5855d0046) (ReplayFast.packedGroup 6 0x33e1ce8e08819b0e9c1d08e0281472dbc487409d8346179c13f86c3024e1b843ac813d1265013e04a8b45008a194c02b81c9009d0256168877f103a0fd202bcb45008a132411b8afc809f0e042648036808b14c4096403784c22bf41d98d3f027a3632014c003129e03a400284eb0a1e1d5a001c003009e00140148ad300060b443bf82e302e207bc4c0865309e204645a3804501ea069c334803700060b443bf817103de001401484f1023203d41fa898101860c8c3348ad3168e069c02282e30ce6194c2ec820f0cca11542d48b71014900a60018029009f1dfc168803d85c603ea014c00305a21dfc171817103de26040028653005204645a3804501ea19a41fa80c51d5e00f401bc1c30a920292014c0030efe125c002850f05a20b8c0b881e7130219cc32980290386101415c802d0c0e00da016c40b045900a600182d10efe0014171877f092e13ac086850f05a2260401480a502d6194c0618a9100c61012014c77f0f1a05c40f3885305a219cc32986630dd9000e0028003001a006c05b80bb00520464287802d09e22b4c299854c805b000c48480fb0006003400d80290232013c002400380ae000c01681eb07f60cf426480a309ce27ba016c003005a0aac31c8ed3005a0aac31f8003000a194c04a81c9028a09c4311833d11fe13241924095828a0b54096803d81860272016c057168e0114001802d01f6015c5a3803d000a11640018a7714ca03cc32286391d5e0252033ca7f061e287a016c057000600b201ec00302aa015c5a38005100a1542001c05700061c0c08289810c7218fc26a833d000a00f4569823b14ca14142c080d50bc2049c04b85570f3a1a9c3b7403d8e0607ac48f89810c7e2b3c19e800509f21414264803d0a9205e4030c4bb01a900f6264833d01aa0e3c19f8066807312e401c4003800a00f415582d500062b4c0304003807a0aac16a827103ce07bc01386430c7218fc3228057000a194c27c87b5025a000c0618381039202762ec858d041d000e47f84bb025a0dc4058809b000615245b883fd1522070c18a403d80ae2bdc002803d013a14445698a6500ae0cf401b854701aa29941a784d50bc21b0c0b08af5094d018e3388062813b00f40028ad314ca0d3c02b833d01aa025e2f081270d8601ae58b805d8aae159c34e89d4807b015c57b8057067a001402e803d0656041426a8a77071e019c07982cd0c860b8442585d9023208bc0098581063e13240838a0c80bb015c02e84f9067a00143298a770976019c31f82e1099205e42a482011521017619e803c80af001402e806b00ae0aaa035c00500ba01ac23c80fa80d7017400280fb0ffa019a02ec00509d6017415582d500c304c43da405d800a13c4027c4eb067a299401ec4c901a900de05287ef0a9d001600280ad0f1a1df44a78909017602dc29780d502c20cd428f87ec805324243da4005805226040f586450c7e18e416881bb006e0334014870303d600dc363803d130218fc32282d10c7206ec5678005012e118c48f84d509ea177c02780a5071612cc0c0805d0b020cf406a83190bc2049c3b7864b15ea155c34f8a3d0e922d92027c4f50976118c0b740378052260431f81eb0c8a0b4431c81bb159e1c0c08a80371da60b4c557403780521c0c4c082d310a618fc0f5864505a218e40dd8acf000a125c0308703022a125c24a803709da260416882d50262029431f81eb009e068c587809c80c326040f58645159e190c23180ed0b9209e2027c33d01aa178432580a506ce01ac18c852b0ede05840278a1b0b0212ac1138127055a1a7c2fd87490eca11440ff8924806f260416981eb155d00a60028029106a00a4002833d00c200dc13882ab0c720b54067894f044602c4105812d0e56130a067c639019b3b4c0664037867a033c4a780371716039c363822301fa2b4439584d681fb179433d872b06b6283a067c02d15a20336395833d0992028e64781511b2500b601680fa80c300a400284fd00c209c4155861703de0b540ef81010146219c04d40a385461ed4096828f054613d425d812d018625442ec820f0b020d3c19e8003036a0dcc7548871024a2802030c02909fa018401b86170d8d01be32586a50b120f841ee84530ad50186014832b09ea13f432e833d000a01840f781190566008c037809b016a3b24143406f8ca613f408c84f50cba033476489aa80c30a8c27e802d065613d432e8eb9123e1b1c3228013007a01840c9827701fa097c7484061854613541a78463014a07d419e80d50632178400482910b022bd40938a3d0a1228ea016c32b14ee019c170815c805300140f08029067a00b4568806104e20aac1c381ef0c8a18e416a876306be025409884e109850186016810d00c23e74787806e80c304540868029005a01845c580cd019e079c29c87d5083e028a067cb8b021a194c100851501472404037c12d01f501860868029005a001403780a300c203ea037c029005a2b4419e8eb9019e253c07380b100de043409686390c8a38a2051c33d02621b6c1e684c90145033e086833d1d7218e461384c901f61b6c051c20913f500b61a78029000a04840f381ef1396008c01685b10146033c480812d0f6a0346074894e819f0aac31c8c2700c21ed427d802303be23fc7f784bb098d00b609081e703de272c0118029000a125c24a802d1f3a)) (q (ReplayFast.packedGroup 6 0xc1b0805306da00a4153898103d618fc31c81bb057613d40aa42bb86da0c52153c463054e000c1b0805306da00a4012833d049a0aec174817904460a7414342e98006014c0048155044a088c01a829d12090aee153846300060d84029836d0792008c19e84d50cca025c12b8178854f0d84014803309920cf423184291c2638741ce8e0a8053004c01180250066000c2ae8029044f0ac4529867d0b86091c05980c3013e2da2067c5e1032e049c2a5864b0aae11bc32d8acb142900a6014822700060d8402980cf09aa082c32e8420819f118c014800306c2014c1b683c90ce2175c067898103d618e40dd40cf88c60cf404b80cd819e03346ff83b31c19025e2f08197012e0de45e3888e8053089c1b080291632088c1fd429d84e21a5c2104029844e118c2c083610006014c1b68023067a1354332825700521c0c082817900bb17840cb812706f22edc02e4257929e13d405888f70d9101162f081970a96016409340298ca60f6c11386650576000c1b0805306da13d401482e104ae19f40c587e9008900a6011802502ba00a4364422786c2089c001425787b6157401180251542030c0968700844f014c231858d09fa06f2019c33d000600cc02f8001044e14644a4840706be0ba43b985de844f00cc37280030066017c221802506be0dac5648053044e0a9c12b8c270b1618e4155875d0bd21a044d94257804a2b943d484c9004a2b941af801308860cf40908e011bc61d742f486b7013e0a747018d011bda0fac12b892e854f2b3c29a422780660094564833d0006017c00082f10bbe0dac009805f0886194c13c8e8d084a068c33e85c30cba027c4a786ed054e089a178c58d004a2b2400982f103d608a2178c58d000600cc1af8053004a2b24009844308c613f4395826100c700d4104405f80fa0d9c2034033867a000c019805f00021dcc03142ed87c21c2c45d845309010ba62e08519128a0fdc15ac4070aba0ab610c86d880c7000c01985190ca6018c2ef405f8066000c02f82ad009a18cc61342ad800600cc03e840706c2014c264805f0b8a0cf427e872b17c22d0a02fc00300fa101c1ec85de8067000c02f803304a32b4461386390556044c15140d18bc2065c093854b08de155c3248488806700cc00185df04a226040f580d10e220e02128c279000609441c08b6710d6044c0c8425180be09e44a78463067a00cc000800304a2055213cc0b3016a179a128c5df0ca6014c27a80d11d720aac0f381ef021209545628251080d09562ef80650b5e168c05c8a7281a3191432180d081ff1a7c7548793036903461b88ac5080d017e02f81eb158e017c4c086390c8a07ac07f833d0066000400181bb04aa0e0458c405f800603fc19e805f04f20342148c55d0a69034612a83810f7a03440de427984aa1804395838102aa253c05a829080bf017c13c42a785c2064213cc00301fe095423183810379017e00180ff04aa00cc23185710446253c1388eb9015a02cc02f85e50212191432182d3080e091c5ad837081ff000c0c4840701fe07ac38884fc81ff09e40098023004a000c27e811300a6145c1b280ff0eba21ac0c8427f84fe0a9c4d9427f8bce26fc1074279800613f427d81130a2e1ae42c682ab0fd218e426984450f66179c0598918808b2e3c2694033808a000c03e8407004a00cc3d481eb087e177c74685c304f10116001807d080e0d84029843f067a011427a82ac8327291c3f2885d0de62452036c64b032501163298b0b000601f4203827f05563ae41b08053056a13f402282bf0c0201b421f81530bba2e2c10742bf82aa088c0de4045887e179c06180451f56132a15dcb110ce2054a15ac36d06c2094432e8671062909fe001807d080e18e413f8a1306c2014c21f833d055b1084148c28708c6119430080e90f790a1e0aa81bd044a135a13fc27f000601f4203836100a610fc15185e701863eaa13fc00300fa101c1b0805304fe13d2067ce1b019e384213fc639000601f4203836100a60db40118025087e2c2c269812d02a6030c2d282a3154109de5768a0484c30ee454b822c84bf0cbc41e41bd837a0eac12f8e31074a38aa0dec7ad037a38b41d38e2684bf0ec41cf8e4284a3197418d4209846e0e043d68e531c6a06041f48b56840318ac7548ab883ff324470d83a91c2107d66498e0b076a38720f6c58d046e10a42ef8e3883c3163411b86aa8243041c0908a74838b29b453e41b594562ae41f88ab4834f192c3c38e2f1d5216e41bc8ad6832f0cd44e341938c9a2ecc57f8a7082ef1e1c38d89e70862276a0b7c06f0c4215640b785890ac622ec4f6416f9d522bd415a406b8bc201ac093416b845e2a7c11541259c0a04946f24145820e04de73a880d157904960e2810715fe04861ba837914a9041e1bb8379147d0406510892d128d019e033893c81fb36440a88c8c81db184c30740e78a6204c2051cb49057e02766db813d1ac1025631589d907d9015e51287430c19013e06185d9041d00a60ae852f11ee1342002c641158a1f52001c0050006253c07380b100be1c9c0748029009e2d140f5822305da19bc04a8056809f0014001894f01d2065c014c003129e017c0148b4503d6000c4a780b100be00a404a8b45042a088c07480b50e4e2c8409b80b301ce00143298045009e2b4c11d863905562d1c35480a30139) (q (ReplayFast.packedGroup 6 0x1dfc1718171044603ea004c0030012101c03d800d003600cc4a4867d16a2142c28c85b500a201f400e8383006200d42f9806b019500d60018009080e16d44a485190cfa142c03d800d003600cc5a88031017602b4232838300a202e403e801d067a162c03582c71d5e08440aa894f077d00c641287ff1016126c4014029864e248a004c02900122734001800904a200cc01480310992007c19e805506e60d7c1b180350eee280c02d8a090aae161403089dc80b7388c2c28a08806b2d9c1b9811306262a2c155818b059a056401a805b01021be4325806d0b0a256c1878abc80b7388c70983af192500d601a819080ab0094126833d00a617cc2648a03011203341bc8a090b0a3822018c9cd006100a60048033067a000c32985810b1600a4567803100ba14642e2805506e606941b0835f0eee280c00086b5082e023c5c1805f00b6282202ac00900ba17140018519004a2b3c0198031049a00a42c58581067a194c0298a03011203341bc8bd90d6a1f9c1b38dff02f201542bc821d1b9503363bc8a7e8113382c6f4837902ed01760018009159e00cc01880290b16160419e865300ba0dcc1b0835f07022d9c00081130e221ad4155818b04460b340ac805f00da020655a85d5156d01b637c80dd00aa1cf418880618baa217202fce131c3a0ea4649405d867a014c3bb8a03020e382c02a805b8f561754229885d07c10156423819d157900c60098023004a2e342df829116a20f6c123890301661c32014c58b099100260128033067a000c0148b8d00aa0864018805d06e606941af83630012078402f80610de2016a02fc33d1c4637a404080d08013049c2f08585001101760198029000600c402e805e80c30334500405f867a00945c6805500a60864036805f123628044fb80610d3e1144271876516ea03341aa85f880bf014c0128b8d00aa086419e805f02de0de47048de3010316142c489591575017e19e86f11c4501760018053006600a45c6802500aa00c42f0864b032e049c1bc86c31c721eac0408ea6806300a4001802500662e3402a8219067a160402e805f034a01b409d803300522e34001802500aa017c2c6836306be06941b9805d0b0200c402dc08102de3aa457a81df09aa0a72018c3730b022e340128055067a08646f4803103be15b439f876508a6088c649835f1c2601b41d485f500b500c61b0800107ce05cc6e381c71686103c2048d051c3a034c018808904b6078a0bbca7f150e287a02fc00300a601742c08029004a00cc5c6805504320cf4036805f0277246c50089f707c21a8422885f5019b17444ff4061943a29c43df893480bf0184001805f006600a45c6802500aa1634029805d0b0208641f38359067a03347058de31c0202040b7859708560f5438486df0276137457a413b871615dc01186530cba1bb409d822305c232240a58d1c8277371411c8ded044a1764644812d0fc5033602e8061006600a40018b8d00a616040128055067a0de40b7813b03be033451781c48277017c09d83951642104a09dc023004a0574649812d1a9204ec6cc416f8802207a030c33d00ba008c03082a71d72088c0bc828f025a03520aace0b1bfe378c7008ded1b96165c2bc8956819b1cfc3b28379122627b40e287eb13d1018600180290b1a014c02e8519067a0db41ff80cd0cba01840bc40cd867a000c02984f508420a1a030c023003e0094001822304ae286202ec581000600940148033171a015402e837300110176001803300522e342f08581004a0154029819706f2002202ac1eb00a900262f0864b024e00243d5845300b6192c1f0850910b9016e52883e0805300a41af805b0006014c19e805f00020da4012803300c20174065898103d60aea065c33d049a032c06680d1965a2802066c4630b12161452c83dd154e112c70140cb9c12388c2f6832906f2207a02ec6c300d61c0c082805c80c300a41b5805b0006017c01280330562294c2e182471206056c05984a280b7000c014835f00a6160419e83690b1a016c381810500ba017c00081eb130218e40dd805307f6018427a409792e62ac455987c9153901760cb84e700b9016e00180330052017c1af809700b60cf400180330b1a014c2c0806b08c60fec0ef8223019a069c4fb89e709c6032a066c08103e9016e00180330052017c1af8053012e1634012824d08c6160419e80010716194c26a86650fde1bb4166806b00da016c0ef822303ea02040b781768103248442e85cf108d016e19e805300da09c40828081123628044fb83e108a211ac07e805b078d02060668e031c0e020429d8d8c819b0de450883770cd60c3c51d406b80d62484447885d1852245204bc36b0026008c0128226808b065c2a584db01a100a60018029067a025c00080450ca60552022c045012e00a4019800300a60a9c155810505d2033410586370c6a0dc2066c463067a135406686c300b90ba621484c9067a0a9c7058eb90fc2283c3aa8a02808b0cf404b80010052000c329804502ab2d9c1c081130e061662022c463012e0a9c75c804504460552153c64516110116001858d0cca135402984630b02025c011833d008a05e41118adf04ad0116022805d126e041432182aa812f000c1b0805306da00941538097130207ac31f82bb8c7206ec0b5409788c60cf406681bd0792135404b42a788c6) (ReplayFast.packedGroup 6 0x1f44351406780ce09f2036c18103ba0094148406b80d630e40a88d1280d7052c0a48c6280cf019c64483af1bfd019e1dd83a11915018e25e8c0680c3135437384e080af1ddc02b405f80be052409e8d0a80bf344c09c8d268033157c00c40458fde2b542a74035849606642a74033945608cc4aa400983ba00242ae88148063305420c402d9f3a2e2c74c802d082e02d41be8ba0805b3e745c5841a8033019412a807b16a100260c081dd06d603da001c653000600242898019038600c412084050a26194c0e1824105a205c433487a1018e054c15c80b30efe060c0f3867305c632c41c0894f005a162c35a85728063000c0048653003200d401881c90c6618fc61382ab022613e412c40318012000c28986530032070c01881eb03be074401a80e70066162c1fc8c270c720aac0828045067a023c06a403d87760f047014033867a132401981130f4a01aa01bca7f0fca218453d40358006002428986530032070c56984c9067a00d42e281c91466116c00080a9080e0f5c59086fc806b002456980310006144c32980190386132438381eb03a2077c19e83810242378c0bb8035055604140908a03028a1d1425484e7091900d60f781eb0a260b54170818b007a0642018c33d0006002428986530032070c75c87110c8a18fc31c8b550392309c0ed84c9006200ce1c084f905ba0492018c0030012144c00c8eb90c7e1c4431c8c270eee194c0e184c903921a1c5aa82cd0c8a0cf418a8a0300ce3ae432286530c7e18e40ed8c2705a609c408787110bd60e041bc8dc51bc6380401886b50bfa1824701808901be37b200cc01905a205c43bf800305c600244c086730a26194c0198669080a059405980c7129e17c4569846d034614cc2e5854f0f7210242ef89fd1402174c036403380320b443bf800305c6002433985130ca600cc01a806308da0fcc04780d50e4e016c0d5846710b100d6019800300321dfc084817103de1e3403282d105c600244c0840719622b4c2c68035171a0e0402f894f17161c9c01b405f82e20e0416881e7081607bc339822d0f9e0182019c00300321dfc084817103de1e34032840705a200244c08cb10ce6144c32983330396091402f806308da0fcc019808f0b560e04040823b041e18dc1638b0506e1020600480030a260064168877f011e0b8c07d8cb102e20e040f3810903de19cc3298665167202942a381610d0a01b60368151033501b66d38daf074631c2031c0190efe0b4400182e31962163411b84f905ba2d2202fc01905a2000c3bf810902e207bc3c68065080e0b8c0048981196219cc3298ad30b1a08dc01a8b8d00bd01864c08653041e0b1c05a80eb077a098202fc47b0c8e03045c5804f00be1304257855080bf0e040de84b50d0a017a027c0611b7d006600180090a2601b4004804f15a6008c19e80030a2604c403182ab032219141668639164208ec21d8581003201ae39d872280c7000c004804f00c60cf42898ad3011e04140898eb903be0114011813101a9018e00480030a26013c569808f0226008c098833d059a18e411d858101aa00660cb85e1024e152c3268018809f013c2ef833d09920782027c33d0012000c0318eb90556077c0828109022601ac5698131008a013c20380ad129e0352027c33d0006018c1558113001201ac75c867108da17041c08ad303ce26042ae881503be04140228513011e07bc08481310102013c77b89b90bad023e4a78b8b0ead020611180d4808b065c2f08379008901ae00180090a2601ac036c949080d01ae00180630556044c4c0833d0b1a08dc01a84c9171a0e040908e0880c7000c3218ac5080e004c004851300c601b40018643158a101c00982d505a60b3433880090a2609c4388810500d614dc236859b102a033c0408e810eae253a040c3810a6e004c19e815d1dee26e40bc406b80d6000a036c0030c862b1420380130012144c031800300122b4c035c643158a101c00982d30b1a00c2031c2e103d6017616a81910b36062c01ec09f01623bda018c16b0452051c4a740098006194c00486730f1a0b440b8877f080e26040f3804905c61574018803d0b7e0ac41b38b11087a102c02e86630b16184410f828d1072058202ec00905a2000c658878d080e1dfc171898100921574018803d0b7e0ac421e83670546132a01ec00300120b443bf8cb1007a0174031852b05c61084051406380ba00240018cb109e9018609e8d6680bf359409e8dba80bb00f400482d102e2079c4c0840b00ba1c9c37784a280bb0174329800905a219cc001878d080e2604024855d00aa32c40188b8d007a1dfc18e81830e56118c104405d8ca60024168867300061e34203898100921574658805509f900f6004800305a22604024878d080e15743bf8171196219cc32982230b1a015427a803c80b7031c608405588f61732019c673063a072c0c285a68063000c00482d1130232c401885f3006600d613c894f04fd00ce0018009196200c42f98653006a12fc01940358d5a0aa460840338006002465880310be6118c0b8838104f2088c3c682d10efe0b8c11f8443014900c600480030ca612fc004800305a226040248653196213f439580310066176c1c080350e4e253c23283b6806b00240018cb10e5613f43c6823f0582135a019c4bf02ea118c0314031800600241688cb109fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c61b804103be041426a8193011e2c9204ac215035e3a62047c1df0b02085c0d382f70666025c047864d0c3229345358a39089605bc1b7408f8d3e0f8c3c984a917a6288a037c04100061d3c02286e303be291403740378f1600da037c121005204da020c0450ca619c4020806f00060b3c3c186e30cc20604087810903ce085c53c806504760622037c041008a194c383851315a6070c001874f0f061b8c014810503be023a020c045008201bc001874f0f061b8c082810f0212077c0f3815300ca101c04a8c37052200a43bb8b8709ee05b434f83e10a562a0c389879308a6391453d8a7514de29a43cd856f0bc502561c0846309ea205415f406f8082011432985130386000c3a782cf0f061b8c082810903be014c014808e80a7197c11d8217104d010602287110226014c0c7851703d60104155406d889a292a025c381024207b2022c06d0efe0414168898102e2188c0f781e703be1e34339865315ba01d40228003030229e43308215042e15541e5855d0b6601944e5895d02521dec199804b15a6309c36884d508c601bc52681d30c3901be04a84630d3e0f8c1f087930952114c0378bd314460f742b5406f80de24a2025c06d00060b44022817103ce26043bf807503de1e34329867314f20194094855d13962b741e58181042e08c408281df099a1574336804b10e6070a04ac095106d01160368171008a1dfc0f381ef05a2260403a80df01fe000a06fc78d021a1f54032883300050116036817105a226043bf810503be037c022806d0efe143c24a84e10a562a0c0f1404b8eee0484068823703b60f8410089550096189a06fc7770242034416e870f03b629d2022c06d02e20114168898103ce1dfc03a86530386071a022c1f50006194c03682d102e207bc3c681e70faa26043bf8075021a01944e58add03be070c11b858d008a0b440b88ba5031606a40a44045838608dc339833301be0dcc181874d0089037e36a80d11d52080455a8b23055e0e5a056c6590cae2a32036c0df00061d3c0b98b01015a01b433082cf0ca6039c37188b914ee085410986bf0b5a1dea073c003059e29dc17d40df81be000c036866102aa0d5c0c040df815a048406f80030e9e290c0ee40df815a05cc082800300da1d3c1a7832b01be05540f781810232084c10b80f881bf000c521808e819f19340bb8bc4800b019400240ad80da0f34056800300da1d3c1a782cf0ca61e0c08280df0c96066c07380cf0aae16140bf40cf94620a8443e40ad800601b4330874f069e0b3c329867102e605a45818105021a04542aa855d0abe01941c28b151d5602b405b80510a5e119474c884f02fe033a036c00300da082c108c0ff0dc5082e001806d0cbe05cc104c2cf021a209c1ab815480db01b40aa80030e9e077c1a7813701be192c34f839b0e920ddc52d8a5d1492161462241dd869e04de06f864b026d037e5f180de811f1ddc34f83e10f26114c0da81db0fc22d4c0ee406d811e000c0aa806d01ff197c1678a7706ae0bea036c17302aa077c04780030e9e0d3c07f85bf00da000c3a781e707020b3c5a38a7709f2082410a82170f7908262df82fb05ea18d41cc83930a6903fe3bb82370d3e0f8407f879308a61f843cd81b4811f000c338808f0b7e30dc20181f5950614ac27d84e103c7039c6db40058ce22c9c3238205000905e62918690811f05cc08a8003021a054c032874f0ce20b3c329815503ce205400286470cbe16340478a830a56118c27d84e10f1d023e001865f0b1a08dc3a7810d059e143c0478179045a17647e382fc83c308141038aa082ff192c1f183e10942114c5d68a4f10da05fc50b41d38c9619340e9886e83bb279452f41db87c60f8425484530ad618842ab848b14f500ce0198ab6838f16340e3405d9526017426d8a7483a329d452a8a93156e2ad41e78a150ab61c7438b849f0e5216845da8d0c826f3a9c09b41c789f208dc1c082dd024238d20e2c87d0b0621da0dfc2930aa506f6497895b127a2bc44aa41bb8cc227c419b82cf02e2079c066877f0cd203d43c6865300920614283852915f63fbc29382fb0fba085c397403f8f06043408a8515148a1984167884306fa1c14371809b007e085c0d7ceff05ed069652186a4833b2c4c18240dd842e1b8a040c0e301020b0406e40e38136038c06e419b8cc2201c3418bbb02d203c400041998302085c109810703de079c3c180f90231009e0a98026831724c418e418183de079c33882cf0ca6198453c82fb05ee1574094877d0a7105e617980c081f31e0c32982cf0ce229e42ae85bf003603e42b284cc82eb06fc19041738f06000a0aec213042e1842013c065055a009a0aac6e30005054e05b877d158a04bc49f4149842a03020a3c9d913d61c7a07cc0f912850516167817103ce0334392820705f904ee3ba8115055a214c102858d045104962ab857c808b143c24b804506e1041e28c8949056903de2e084f281cf06e40e0887481bf2adc52a892b156903763ae846081a711d420f8853168101d63a980cd00e90346196825e819f21c4057cb6b169e0ed405740cd818609243e540cb91fe0fd40d7831c81730cb43b440a583961f2c1a140a3855e0a5204fcc911c120ed470d4089884e27ca01ac0350eae1a8a02eca751456261c43b404180ba01040c84029865a00a2040c45b1d2a) (ReplayFast.packedGroup 6 0x1e040c680f512710166319874080af09d43fb40559c2215e46e740538ba618a2028c79b0c5a1cf2025c671059e19843298168808b0dec245404180062c6a01fc55d0db100de23b841e806b19cc17f40338b120162016c5c3048600ea014cac30b2611d427581951286045a013c6710a59007e03d89490cfa1bda00cc01d003e158200bc0030ca60752009c8d309be2372005c003041a073c485400981b63ae40f489ca800b162457a40038ca6005c002800b15a6006428c8949080e000c33982d100aa26040254003800a002c3e1800500062c9432980050016197400c83d1002e14645698949080e000c16787830dc6009c0098095184e085c11082fb05ee04ac25d8eff0682031c2348008804f309c18b8361175e022a00cc1550006006407f8004803300141e6800a801300241aa80ae802b13c4775400b800a002c00182cf0f061b8c08480528017000c0b98019002a002a00cc0050cbe082200ac00500063bac27882108017001432f84f501ce037436840098f8a2ddc3d34005802e194c00286730f1a0b44001874f0dc6079c0f780090cc2002c00c8a45002a1ddc03281bb02c627c4214895509060ccc19689d08033001400186e303ce0b443c1874f00ea0014001878d0dc607bc0f3865305a219cc004800b0f06077c082874f002e170407b80650aba060440e81290c62084c10b8323063a08c42d983cb06660ce400c89970c2900663bb80d10daa0f8c1f283e1095215d4229826300fe006419880571459006622e8ea08013001400b8653001215a400180050e9e1b8c0f3878305a201d40048017000a1e8407b8b8705a229dc27b852b15060272004c00500061e0c082874f002e194c0048a4507e6058c4aa8a9314ea0cb426d80be8013001400186e303ce1e0c3a782d100ea0014001874f0dc607bc0ef878305a2005c07b877701a2041440e8323063a08c419986d500de028c7384005802e194c00285190012009c00182cf0f061b8c330810f03ce00a42e280191292219415984fd012a050c00586ed033a133c2cf8457025614ba00cc0170b8a1b8c1678a6708b600640768ef305ed00a6004803300061b8c0ef874f0eee00a411b8787154616e4555802c80670014001874f020e005a013c009002e0014001874f0f061b8c082810f02121ddc0ef81e7004e00cc01a8b8700521c4c01b40358b8a1e0c08486e3059e299c00c8633104d00ce2148033146e258455c8ac107360cd43624033885200b40198035007e2af41cd8335093100fe5a9873d1cd60fc201ac429005a00cc19a86d513b208cc55e40339462248c047858315c23482016ca2b156a255455b82af00e1002600b8a99000b0024002802d0066055400182cf055607bc33080170b8a194c4c48a7701ce1dec779815c8067000c016800500121d3c00b81990dc500b6002800900061d3c00b802d02e604140aa81ef006a2e1c01940358b8a14440404033869e1ddc3c3871b00ba00dc19a8447017e1894080402d800a0024001874f002e194c33881c9170e1ddc1a784f70a562a0c6db834d07363dc2002c00900060b3c3a7802d0cc205cc08a80050dfe1b8c0198207042e00d403e80bb00a21df43fc88250bd217ba01ac0030dc604540198213040e079c33080170b8a0b3c3a78653007e034c4298a8b132e115c053830b025617a458981b70ef500ce00186e303ce198400b85c5059e1d3c32982f705f63bfc3be812b013600fc0698a8b01e2115c031830a800b05cc08a810d002e00b4001866100121d3c1a782cf0ca6001451988210ff220444058657066a0a7a016c17302aa07bc01980030e9e002400b85150b8a00b422d80e3006a106a016c51500061d3c27084fb005a14ac5418db702a232d2019c0030e9e005c1678173021a04540a98027004a0f7a00cc213042e1812004c0030e9e0d3c16780090bbe10a402086610dfe00cc067815503be1e1c77785b91cd606d411b801880670024001874f059e010433086ff0852177c1a782370b1a308c6f58b03006615540d2404182aa077c00484290bbe000c3a7834f046e163461084290f0e16e4047839b010900665558aa28013000c167874f002e1704020866102e60064073820703c219040aa81ef065619842e0811901e60be41a081b3001212b200cc671059e2c0c086811500310106001874f02e6025c3bb8105069e01143c38eef00821c6c735895f17e6174c05c8fb6812f005c2e080030e9e043408a81530032009c0f3813a811f28c45158b53146d017650f8a210e72289a022c87f052a06e4360404180ba07142c18a3114f62a544c340178ca6011402086730f1a0b440b8877f080e26040f381ef0212005c001805315a625b2025c55d0091005e022804102e207bc0f382d113021e342038cb10ce6194c0018017001615740dd804a802f000c02082d1130205c4022877f021204140f381df196219cc32980970cd201240668145030a074404783370a0e298400b4097808a0104658817105a226043bf810503be19cc04785bf14ce13dc5c3852b150604841c08e32811f1ddc047814f052a2a5419682af1ce20f8411884530646072c5a9815906661434549408f80de0cb40de896080df1ddc38983e114f629d427f8a808083011400182cf0f061b8c084806f00a61f0c00182cf008a1b8c3c1806f0cbe1d3c522810900a6)) (q (ReplayFast.packedGroup 6 0x24012802d0dc607a40f881df0f060414167865f0c9e230c1bc84e7091a1c74229880d11b200d41598027021201ba016c005004a00ec3c186e303d207c40ef8105059e002432f864f01160acc5928ed30b0213540378109004e024c0168a8911cd00b62ab879b0d4a1cf41a3802c8127231c46481c10cae1754142408b8dc607a43c182cf006b197c041402580120014012889c805b39ac34540258cbe3b4c26a8005113207041bc88990d262dea004c03b000a00b4167878300120094167865f079a020a016c03b005a001444e865f1da613541e6808b012a00d405e83330f82024a04ac005079a197c045889d1da6135444d889703822132049c51f0245022e32b865911a10216067879a80a70b3c029808505ce07dc040c8271e063dbc17c80c3025d014e16786e30f06043c0848087104d00ee045805300760202046c7210d1100ee32f8ed309aa2c942c080050076235c2ab879b0e7a1d1421184a9011a230c1bc8d9b0919023659288d70b020b3c32f83cd119e196c1c6857f03f2209c08681f705cd00ee32f8ed309aa2c942c080050076024c0e0808c81272c942c0864f1052221419687830ad22224446810507de221a046c9c90e6e150475483790d6500ee0028a4510521f041e6865f1da613545928581000a3aa41bb83730c96272401d87370b8a14542a28449073a0ed4382841107a605b46334081811a022c002808111b6230c445858909ce024a040c64b09d20254448808111960cb4176409589d207042c48451086e114457c888881270cb457a408d800a022c0298a450f8220a4162864b011a236c417888b0b120abc5e78f0518c217ec1da8ea8811b29141e6882909d21f044e487370e9615042288a1a8117077c3718053800a197c11d8881113a160476984d50c96025c02983cd1135021619580838106208c36e882681070be417b8157075900c6018846280c301341c0405395ea226201dc2b7117900ce25882ea805b2c942c78005805a001400180830dd22102016c003000a00b461b8bd71a120c9c2e382bd12fe19cc0198687080609a4053838106a22f2a019c003000a00b461b8bd71a120c9c4bf803313820b5c15e89af137a147c2ac85d516c61e4c3a88e8304620c8c573815908fe2632019c2d7057a171c34c87330ec2090c0468339012605d2016c005000600cc5eb8d09064e25fc01689c1138626f42e7809c805b0b5c3998761066e024c0164033800a193c32f803b15a63b4c11d84d509e2160401980530ce60b5c3e6833900c20bec10d821d0006177c04283511551014e001897d11462bcc3b2835112f217dc08d40338006197c76984f115a6193c019853705be2f9431480530a22155c51a8746806714f447e88f9006623ea01dc005011600ec0018095135a0d1c1a9811b17ca26ec042881910a21e641e485031316295c74d4095800a00ec0018085012a26a404ec34706a2027204ac003012a046a04ec5831e02206201dc08b000a000c2e1809d05ae1ccc3b0824306660cdc01d809317ca18a402980a10b062f4c0ef879703f62d7a050c2430b86000c01d809313b218a2049c55d02ce01940f2809303990276001800512ea00144bc8003000a25f42288589068e057a045c005000614f4045833311fa000c422858308a2057a045c00311ea0b5c32f831d05f206a404583cd015d02562e8858909d2147c05c408f85b62502030c3491d9204ba014c7650f26023a002c029186e01845698003079a027404a84e70009025604a89ba813b192c4cc8c1d13210186014865f186e000c0308ed3047613542c080a1013a268c1c683790cae148c57440a189aa00144dd409d819e0de43e940618052197c61b800300c23b4c11d84f10b0226544cc80a3131d01860148003186e01840508003186e018404e84e90382268c28e8b1f0d1102762c2809c814316144ce80a3135901864d4883909d2070420a404584ba0112014c0030052266c1bc84e70e1d00a603080030ca203443308ac3100e034c4e080cd005225fc33982d702f61a541ae87b910c500a600189bd0baa201c1b980290b0a1abc30d8771131a08cc1e4845b0142241a069c0610a1e19440e180cd80c203444038373000613ac4e189bd019a155c32b85d30fa61cf4735842317a62fcc5b281250666146c28040d180c2000c4d289bd0cb6192c06889c10baa05e2068c003134a26f432d850f0ca2148c0e1864b1386174c348406180c2000c4de8003012a266a030c003137a26bc0308003085e26f2030c98d0a2a147c2c286570c961a7c59a8f710e6e0dcc030834d0f2100de01b810b06fe044418440cf8e7a1cfc7358765011d03364e1858313790276228809c8173114429f8d690be902562c28379012902be1bc88f8814f0de44cd40a3953612742de87970ece023a04dc7370f26026a04ec64b0ba6282a04dc52112a63f7a047c5d3011d025e32c85211b3e0ada04ac64b1669023e1a58bd28117211429e88fd08a2040a042c11f023500fe0f4803f139502061bc88ca80ff18ec1a0893b018a1a3203ac5c70dc607a43c186530e0e1a0c27588070a1e100c06981bf166609040008fc71e9101c6167801b016e1df419d406f8cc20b3c75c81e90f062d1c53b819f1e060bea01fc515007e0df41ec826d0831008601082d9040a209a031c343035a2bea02ec0990a32) (ReplayFast.packedGroup 6 0x31405a80c701760b0c3eb82c8803f009400f403d96421a0437d403b800a016a011cb2100450076002801d067a007411d86391306144c0028063018600ea00ec513047618e44c1801d063a059401dc5330a9d00764c18005003a260c1fc866f09aa068c01d8032802b07fc00a8e0d075e3232019c00515f61ed406a851b020a152c093819708de00cc53185d680770fe42898b210f4a3e8c0018022802726d42c389b0800f001c0094037881a04fc3db403583fa1ac2019c4d90d9500c600288ae804b000c012401385a2004a016c20303b20292015c5890b0a26ea013c0050679009600288b4804706440c680f502390086099813101621b4a00fc00512e100765478afa8037027c01e8c8d0766322200bc00303ae02941528730802b0f041d38c8a8027029414d8730801f08f414088e880131a1406a4005801200143e380030f5d0026009866100120b3c0018005002a19cc15586e30086239457183cd1da63e8c00788b9002e0bec17b80d702563c7425b84bb1de63f1c7fc80ab029a04d401580ef01b23c340d085790dae01ca00bc6770ce221ec7818879010e0004573859c802b004c3308009059e000c3298005002e239456983cd1da6231400e801505f61d7c00d806f02fa043c03288e1117e126c46a401b8026198400482cf05f612c400a80030ca6006c4a5842c803b0024009801d000a000c00b88e5079a21ec00f85c7101e01bc371818710f209ea00fc00900060c0400d401d802619840048003000a2b8c47240138026002200dc6e30011005e3c180088027000c00288e5059e000c32f803b0f06043404086e28013004c0048c370039003600f8790801300240068ad300390026004801d001a00144da89a700da0f344c984e51362147c00b4009800a26dc004800d079a001400d85190132172402e87f7166e0244018401b8036269a00fced914510056330808e801b00140068c37136d00360068005136a267c4db865f002a08ec4c985811362007c1e28984803f003400289b70cbe008400a864f001214442e484a5003e14dc04c87f7049d007e0028009001a26dc3278511094a25ec4cf80151326197c76984d5003d003600289b7000a00344d389b5130a113c00289a7133e137c4da8521002e26c2006c005134e267c26f89b50cbe14844d8800d1ada174c4c9879308de1c641328139090d00360068519004200dc00289b1000a267c4d38521136a00240068099002e11245bf8497166d003600289a7133e21c426f8005133e269c29089b50a821cd47358d6d136100260098005001a26dc00280090cbe30dc11d8581000a26d4165869f005226c2006c005001a00544db401f960e02fa006c00d003b00144db40198cae048a00bc53f0c7a2fca009c005113d0036002800d113d003e0078023025211f403f87da801b001400b89a7059600340e0800907c6140c4da89a70d3618ba006c3cd0cbe00840028017136a269c0e08017001a00144d380190092004a00cc0050596197c327867100320a240d1808905ae217a00cc005134e14ac48e801d00322ffa00ec4510a85005e0028c37113d003600289a7000a099c00b800d079a006e004869b109216544da400d85ae19cc00288710cbe193c144801b0cbe00143e683330019006e5b9801993620e344cf4017800a004e4da89b112ee114419a858702bd0036056890c801319344c94005800a003400487ba801b004c00682cf0012194c002801b0cc2005c52286e30f06144c084810f03be041400e801f0b2207a447588ef119a051c23888f1008a171c120872d1182116c00c401f8cc200341678009000a192c449808705ee0ccc47588ef065a218200bc005001a006c167801700de21a200bc005001a004c00d8009002e01d43718aad03be009200bc013003e006c34184eb0b2611d45618005001a198416786e3046a252c00b808713a60bdc7d18eff11da237a00fc01b0cc2004c00682cf000a007c43486531586043423a8593004d007e16785c300de1b8c06d803f0095006e0098009001a194c002801b148a1b8c01d81df0c660074016801f155900b6012801f96aa072444988ef119a230419685b6803b0014006801b0dc6077c00985130012194c0e188f1155a007200dc009000a1ec4004800d000a1b8c0ef801f00350096478801d810a23aa00cc019003a030c33a401d803224ec2a7401985fa0bd40d8854e8027003400e86e303d207c43c18013056619840ef82cf0012194c002801900de042401387b111d623bc2ab85d5004a1a9200cc00d003a1b8c0f481f10f06004c159866103be00241678653000a291408680270f62007c71788ee802700343c18105001200140098a450031004e469801311ba192c04b801f865e20c200ec01d000a00243d8401d8012003400286e303be224c196801b84a623aa00cc8dd119a00b4469400d8012001445240098012001401a80530036003400e86e303e61e0c08c8b25059e02dc03e807700f601e432f864f1292007c4e2867901c23b4c028860310f20b9440082fb003200ca029c3cd00a3197c0384035801200143d140098cbe002476984f115a6001401a803b859e014c3c1808303d21b8a01ac00915a6001432f803508e23b4c26a88a106f2121438b808d113500d632f8ed309e2001444c402d8b760d3438a4025868e0142004c0050076))) (q (q (ReplayFast.packedGroup 5 0x5e16880168017001444a80010b02007c2c5801b12d625a400580190051002e2c4800b17a5005600288b2801f124c1c0400b8aae174c3c987950f2e1cfc2de89de80030004002800b12ce000c456400b803e002c0078005002a23cc4e4801d12ca137c04d401d800a007c005864b001e070400a889511e6007400d8c3d09aa300a00ec0050cde309c26a865d012e259200ac64b000a000c441832d0cde135411d80970cba0042005c00b000600c2007c01f0002001400a800f0021006e459800312dd005600a84df0b8e20ac29086590382048c00cc3471391005600c80030a42137c325800512de00544b540198a42137c3258005116222cc00ac1c100320d1c3cf4013800a22a2008c965000622aa007c4c50cf5002e0028968800300044c1801e8003000400f866f07f208ec26a8655001e000c00288ab105a22c4454800b15b5003e002883f12d6258c4b2838d15b61c5c3908013139d002e1c687170e4211ca000c01f001e02cc008868f130600140618133000208ec0d186330cde00742a380c102c20054001846d001622c42c3828d0bfe22ca00ac0050027148c4b24011803e001411d86391d72225400f823b0c723ae41fc85130022008c1174011803e08ec31c8eb91306001400780c3026602cc00081a30c6a19bc00e854705360a5c15c8e8d0532119c3f88011009e09dc366868500a900460158012801f0014000801f0cde007411d86390a8e144c02c801500f2003c05880eb01d21e14107803f01ea043c75c801b1ded003e00285130002007c00e823b00b2005447f807913060fe43198011034618e4064813f02ca00940c88b8b005a0b1c107800e805b007c002860b00c2083c4538066804b2c840c1840d0556119c305803e802b063417780e5006d0046327851306860cf439381650cfe00d40d5400f801e0302000c0150022116406380c5086602d4002801f1306016c099823b000218e401282c9007e11b475c82ab008600b400dc01b014900b600288a701a9009600885130866007c002805b00020fe4327801508b2031405a80c70006083c16380570d6205ac115826b04e600b45864015816a00f2008c0b5018e144c002801f047618cc31c8015014a1ac40ad80251d3201a400884a304d60a0c1244025804a007c4c185d70fbe2bea012c005003e08ec0638639002a02940ad85130c661ac41fc80b50066128c01f8eb9008e006e1378b94802b007c01d8005130602d40638025007a083c45380150af6006a01fc005041e2252012c513004a153a019c0b5018e01841c482c6804b007c01d866f09aa0314002898302660fe42898441004a000c0118032804b) (ReplayFast.packedGroup 3 0x40028003114d000600080070efe0b4400282e2800f001c02080fa800f007c3bf82d11d7219cc0028665004a032c0208817000a0b4475c80410012054409e8355069a312400380d48013007c33282d1000a19cc0148011073a319c01186e5003631c4220805b001231b2008c01f000a005c62f82d10ce6000c634801918ce22c42bc838d18e200443008279087213bc2344029876a0e8c0a08d2b003234b2012c49700490076339801d000a229c0544027879a007a003c003000d007633980268037007400d4019803a0062012c01d1011008e376801d8ca6002a00dc039005d001e19e8727000d006621a803915a9)) (q (ReplayFast.packedGroup 2 0x23fc09680b1002a013401a800f061a32240a88d8c802b0054147845101f900660208001067a001c0354017803e1f0c004c0190012001c0018a65002d002600380088023001c00280110033000419e4011800a004200bc05f004201aa008c01f15a60044155828b00bd004600f8ad314ca002602080d4800f) (q (ReplayFast.packedGroup 1 0x419e8009004e001c0088003002622b4272800f0f820104631814b0019003e0018011115a00240138001067a001c00b8041003a006408480d5003e) (ReplayFast.packedGroup 0 0xb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31123 : (runProg 6 (evenMask 217) (s31123,get4 s31123 0) p31123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h54 h63 h64 h76 h80 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u12 Z1400 12) 28) 32)
  have u26 := (R u32 (R u28 (R u12 Z1406 12) 28) 32)
  have u20 := (R u32 (R u28 (R u12 Z1411 12) 28) 32)
  have u60 := (R u32 (R u28 (R u12 Z1413 12) 28) 32)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31123 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4571 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z943 u27 27),(R (R Z5496 u27 27) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1955,Z6644,Z1955,Z1955⟩,⟨Z2910,Z7770,Z2910,Z2910⟩⟩,⟨⟨Z259,(R (R Z5057 u20 20) u26 26),Z259,Z259⟩,⟨Z1129,(R Z5786 u60 60),Z1129,Z1129⟩,⟨Z2145,Z6831,Z2145,Z2145⟩,(R u63 Z3229 63)⟩,⟨⟨(R u65 Z430 65),(R (R Z5203 u26 26) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z6052,Z1447,Z1447⟩,⟨(R u45 Z2310 45),Z7001,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3651⟩,⟨⟨(R Z677 u46 46),(R Z5363 u26 26),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6341 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2666,(R Z7421 u80 80),Z2666,Z2666⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4704 u60 60) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,(R Z5557 u60 60),Z1009,Z1009⟩,⟨(R u7 Z1984 7),Z6709,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z7795,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z297,(R (R (R Z5083 u20 20) u26 26) u115 115),Z297,Z297⟩,⟨(R u71 Z1169 71),(R Z5840 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6862,Z2187,Z2187⟩,Z3335⟩,⟨⟨(R Z492 u76 76),Z5232,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1497 u94 94),Z6136,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2407 63),Z7164,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3716⟩,⟨⟨(R u7 Z720 7),(R Z5386 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1821 36),Z6420,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7464 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4938 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,Z5718,Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z6744,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7824,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5146 u20 20) u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1227,(R Z5869 u60 60),Z1227,Z1227⟩,⟨Z2232,(R Z6886 u80 80),Z2232,Z2232⟩,Z3454⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5280 u115 115),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6216,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7258,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R (R Z5413 u26 26) u60 60),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨(R u36 Z1837 36),Z6484,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2806 126),Z7508,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4972,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1098 u54 54),Z5754,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2076,(R Z6782 u80 80),Z2076,Z2076⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5179 u20 20) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,Z5988,Z1322,Z1322⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6906,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3527⟩,⟨⟨(R u45 Z615 45),(R Z5310 u60 60),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u65 Z1692 65),Z6284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7287,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3825⟩,⟨⟨Z883,(R (R Z5462 u27 27) u60 60),Z883,Z883⟩,⟨(R Z1921 u109 109),Z6588,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2873 u115 115) u127 127),Z7639,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,(R (R Z4352 u27 27) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4655 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R (R (R Z5501 u27 27) u60 60) u115 115),Z964,Z964⟩,⟨Z1962,Z6660,Z1962,Z1962⟩,⟨Z2917,Z7774,Z2917,Z2917⟩⟩,⟨⟨Z269,(R Z5063 u20 20),Z269,Z269⟩,⟨(R u7 Z1139 7),Z5799,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2160,Z6848,Z2160,Z2160⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z472,(R Z5208 u27 27),Z472,Z472⟩,⟨Z1458,Z6072,Z1458,Z1458⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),(R Z7038 u80 80),(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,Z3668⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5369 u26 26),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6352,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u36 Z2678 36),(R Z7440 u80 80),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3877⟩⟩,⟨⟨⟨Z35,(R Z4904 u20 20),Z35,Z35⟩,⟨(R Z1018 u92 92),(R Z5573 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1992 7),(R Z6716 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z7800,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5092 u20 20) u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R Z5845 u60 60) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6867,Z2207,Z2207⟩,Z3378⟩,⟨⟨Z535,Z5261,Z535,Z535⟩,⟨(R u62 Z1509 62),Z6160,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2434,(R Z7194 u80 80),Z2434,Z2434⟩,Z3733⟩,⟨⟨(R u71 Z742 71),(R (R Z5398 u26 26) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1825 36),Z6436,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2752,(R Z7469 u80 80),Z2752,Z2752⟩,(R Z4150 u20 20)⟩⟩,⟨⟨⟨Z87,(R (R Z4946 u26 26) u114 114),Z87,Z87⟩,⟨Z1072,(R Z5723 u60 60),Z1072,Z1072⟩,⟨Z2030,Z6753,Z2030,Z2030⟩,⟨Z2965,Z7829,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z333 71),(R Z5153 u20 20),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u96 96),Z5902,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2236,Z6890,Z2236,Z2236⟩,Z3491⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5292 u114 114),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u32 Z1608 32),Z6232,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2491,Z7264,Z2491,Z2491⟩,Z3786⟩,⟨⟨(R u1 Z823 1),(R Z5422 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6500,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z7565,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4295 u26 26) u115 115)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5006 u114 114),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1105,(R Z5759 u60 60),Z1105,Z1105⟩,⟨(R Z2081 u100 100),(R Z6788 u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u71 Z367 71),(R (R Z5184 u20 20) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6008,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6920,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3545⟩,⟨⟨Z646,(R (R (R Z5321 u26 26) u27 27) u114 114),Z646,Z646⟩,⟨(R u65 Z1700 65),(R Z6300 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u54 54),(R Z7298 u80 80),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3829⟩,⟨⟨Z895,(R (R Z5468 u27 27) u115 115),Z895,Z895⟩,⟨Z1925,Z6604,Z1925,Z1925⟩,⟨(R (R Z2877 u115 115) u127 127),Z7659,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,(R (R Z4362 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4688 u60 60) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u115 115),Z5532,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1971,Z6672,Z1971,Z1971⟩,⟨(R Z2926 u128 128),Z7780,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z289,(R Z5070 u20 20),Z289,Z289⟩,⟨(R u7 Z1146 7),(R Z5804 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6854,Z2171,Z2171⟩,Z3319⟩,⟨⟨Z484,(R Z5215 u27 27),Z484,Z484⟩,⟨(R Z1470 u61 61),Z6092,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2388 126),Z7061,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5375 u26 26),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1802,Z6376,Z1802,Z1802⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z7456 u80 80),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4919 u20 20) u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5579 u60 60) u115 115),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6726,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7810,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5097 u20 20) u27 27) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1198,(R (R Z5853 u114 114) u115 115),Z1198,Z1198⟩,⟨Z2219,Z6875,Z2219,Z2219⟩,Z3386⟩,⟨⟨(R Z543 u76 76),Z5268,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1520 62),Z6180,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2452 u127 127),(R Z7199 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3739⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5403 u26 26) u114 114) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1829 36),Z6452,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2761,(R Z7480 u80 80),Z2761,Z2761⟩,(R (R Z4170 u20 20) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4950 u26 26) u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5738 u114 114) u115 115),Z1076,Z1076⟩,⟨(R u36 Z2047 36),Z6759,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7843,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5160 u20 20) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5942,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,Z6895,Z2240,Z2240⟩,Z3503⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5299 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6248,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7270,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R Z5427 u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u45 Z1885 45),Z6516,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u63 Z2827 63),Z7605,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4316 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5036 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5775 u114 114),Z1114,Z1114⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6792 u80 80),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5190 u20 20) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z6024,Z1386,Z1386⟩,⟨Z2280,(R Z6933 u80 80),Z2280,Z2280⟩,Z3613⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5325 u26 26) u27 27) u60 60),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1706,(R Z6320 u80 80),Z1706,Z1706⟩,⟨Z2620,Z7362,Z2620,Z2620⟩,Z3833⟩,⟨⟨Z907,(R Z5474 u27 27),Z907,Z907⟩,⟨(R (R Z1945 u46 46) u54 54),Z6616,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z7705,Z2888,Z2888⟩,(R Z4404 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4699 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z5542,Z1002,Z1002⟩,⟨Z1975,Z6696,Z1975,Z1975⟩,⟨(R u57 Z2933 57),Z7788,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z293,(R (R Z5078 u20 20) u26 26),Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5812 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z6858,Z2180,Z2180⟩,Z3323⟩,⟨⟨(R Z488 u76 76),Z5228,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1487,(R Z6112 u80 80),Z1487,Z1487⟩,⟨(R u126 Z2394 126),(R Z7077 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨(R u7 Z713 7),(R Z5379 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6400,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2738,(R Z7460 u80 80),Z2738,Z2738⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4932 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R Z5711 u114 114),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z6739,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7817,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5111 u20 20),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1215,(R (R Z5860 u60 60) u114 114),Z1215,Z1215⟩,⟨Z2223,Z6881,Z2223,Z2223⟩,Z3428⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5273,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1591,Z6200,Z1591,Z1591⟩,⟨Z2461,Z7227,Z2461,Z2461⟩,Z3762⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R (R Z5408 u26 26) u115 115),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u36 Z1833 36),Z6468,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2769,(R Z7484 u80 80),Z2769,Z2769⟩,(R Z4176 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4962 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,(R Z5744 u115 115),Z1081,Z1081⟩,⟨Z2064,Z6763,Z2064,Z2064⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7849,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5174 u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5972 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),Z6899,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3519⟩,⟨⟨Z599,(R Z5304 u115 115),Z599,Z599⟩,⟨Z1659,Z6268,Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z7276,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3820⟩,⟨⟨(R u65 Z851 65),(R Z5457 u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z6572,Z1903,Z1903⟩,⟨Z2848,Z7621,Z2848,Z2848⟩,(R Z4342 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5047 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5780 u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z422 65),(R Z5198 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u92 92),Z6036,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6941 u80 80),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3642⟩,⟨⟨Z657,(R (R Z5335 u26 26) u115 115),Z657,Z657⟩,⟨(R u36 Z1726 36),(R Z6329 u80 80),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,(R Z7400 u80 80),Z2632,Z2632⟩,Z3854⟩,⟨⟨Z917,(R Z5491 u27 27),Z917,Z917⟩,⟨Z1951,Z6632,Z1951,Z1951⟩,⟨(R (R Z2902 u54 54) u64 64),Z7728,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4416 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4584 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z944,(R (R (R Z5497 u27 27) u60 60) u114 114),Z944,Z944⟩,⟨Z1956,Z6648,Z1956,Z1956⟩,⟨Z2911,Z7771,Z2911,Z2911⟩⟩,⟨⟨Z263,(R (R Z5058 u20 20) u27 27),Z263,Z263⟩,⟨(R u7 Z1132 7),(R Z5796 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6832,Z2151,Z2151⟩,(R u63 Z3230 63)⟩,⟨⟨Z436,(R Z5204 u26 26),Z436,Z436⟩,⟨Z1449,Z6056,Z1449,Z1449⟩,⟨(R u45 Z2313 45),Z7003,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3653⟩,⟨⟨Z683,(R Z5366 u26 26),Z683,Z683⟩,⟨(R Z1760 u100 100),(R Z6344 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2667,(R Z7433 u80 80),Z2667,Z2667⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4714 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1012,Z5568,Z1012,Z1012⟩,⟨(R u7 Z1986 7),Z6712,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z7796,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z298,(R (R Z5084 u20 20) u26 26),Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R Z5841 u60 60) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6864,Z2188,Z2188⟩,Z3341⟩,⟨⟨Z493,(R Z5233 u60 60),Z493,Z493⟩,⟨(R Z1498 u94 94),Z6144,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z7169,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,Z3718⟩,⟨⟨(R u7 Z722 7),(R Z5387 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1822 36),Z6424,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2746,(R Z7465 u80 80),Z2746,Z2746⟩,(R (R Z4128 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4941 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,(R Z5719 u114 114),Z1058,Z1058⟩,⟨(R u71 Z2022 71),Z6745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7825,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5150 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u96 96),Z5878,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2233,Z6887,Z2233,Z2233⟩,Z3456⟩,⟨⟨(R u12 Z555 12),Z5281,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6220,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7260,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3780⟩,⟨⟨Z811,(R (R Z5415 u26 26) u60 60),Z811,Z811⟩,⟨(R u36 Z1838 36),Z6488,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2807 126),Z7518,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4240⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4975,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1101 u54 54),(R Z5756 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2077 u100 100),(R Z6784 u80 80),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3069 u115 115) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z5180 u20 20) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5996,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 Z2253 36),Z6909,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3528⟩,⟨⟨Z620,(R (R Z5317 u26 26) u27 27),Z620,Z620⟩,⟨(R u65 Z1694 65),Z6288,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,Z7288,Z2563,Z2563⟩,Z3826⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5464 u27 27),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1922 u109 109),Z6592,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2874 u115 115),Z7652,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R Z4356 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4668 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u115 115),(R Z5503 u27 27),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1963,Z6661,Z1963,Z1963⟩,⟨Z2920,Z7775,Z2920,Z2920⟩⟩,⟨⟨Z270,(R Z5066 u20 20),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5800 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),Z6849,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z473,(R Z5211 u27 27),Z473,Z473⟩,⟨Z1459,Z6076,Z1459,Z1459⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7044,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3671⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5370 u26 26),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1765,Z6356,Z1765,Z1765⟩,⟨Z2710,(R Z7443 u80 80),Z2710,Z2710⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4905 u20 20) u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1020 u92 92),(R (R Z5575 u60 60) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1993 7),Z6718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z7801,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5093 u20 20) u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,Z5847,Z1177,Z1177⟩,⟨Z2210,Z6868,Z2210,Z2210⟩,Z3382⟩,⟨⟨Z538,(R Z5262 u114 114),Z538,Z538⟩,⟨(R u62 Z1510 62),Z6168,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7195 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3735⟩,⟨⟨(R u71 Z745 71),(R Z5399 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1826 36),Z6440,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2755,(R Z7471 u80 80),Z2755,Z2755⟩,(R Z4162 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4947 u26 26) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R Z5732 u114 114),Z1073,Z1073⟩,⟨(R u36 Z2041 36),Z6755,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7830,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z5154 u20 20),Z334,Z334⟩,⟨(R Z1234 u96 96),Z5906,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2237,Z6892,Z2237,Z2237⟩,Z3498⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5293 u115 115),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6236 u80 80),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2501 u128 128),Z7265,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3787⟩,⟨⟨(R u1 Z828 1),(R Z5424 u27 27),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u45 Z1873 45),Z6502,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2821 u114 114),Z7597,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4296 u26 26) u115 115)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5008,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1106,(R Z5768 u114 114),Z1106,Z1106⟩,⟨(R Z2082 u100 100),(R Z6789 u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5185 u20 20) u60 60) u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,Z6012,Z1379,Z1379⟩,⟨Z2269,Z6923,Z2269,Z2269⟩,Z3546⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5322 u26 26) u27 27) u115 115),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1701 65),(R Z6304 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u54 54),(R Z7299 u80 80),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3830⟩,⟨⟨Z901,(R Z5469 u27 27),Z901,Z901⟩,⟨Z1928,Z6608,Z1928,Z1928⟩,⟨Z2878,Z7687,Z2878,Z2878⟩,Z4377⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4693 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,(R Z5536 u114 114),Z997,Z997⟩,⟨Z1972,Z6680,Z1972,Z1972⟩,⟨(R Z2928 u128 128),Z7781,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z290,(R (R Z5071 u20 20) u60 60),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5805 u60 60) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z6855,Z2173,Z2173⟩,Z3320⟩,⟨⟨Z485,(R Z5218 u27 27),Z485,Z485⟩,⟨(R Z1471 u61 61),Z6100,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2390 126),(R Z7073 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3679⟩,⟨⟨Z705,(R (R Z5376 u26 26) u114 114),Z705,Z705⟩,⟨(R Z1813 u100 100),Z6380,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2719,(R Z7457 u80 80),Z2719,Z2719⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4921 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5581,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6731,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),Z7812,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5099 u20 20) u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R (R Z5854 u114 114) u115 115),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2220,Z6876,Z2220,Z2220⟩,Z3388⟩,⟨⟨(R Z544 u76 76),Z5270,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1553,Z6184,Z1553,Z1553⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7200 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R (R Z5404 u26 26) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1830 36),Z6457,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2764,(R Z7481 u80 80),Z2764,Z2764⟩,(R (R Z4171 u20 20) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4952 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5739 u114 114),Z1077,Z1077⟩,⟨Z2054,Z6760,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7844,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5163 u20 20) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5956,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6896,Z2241,Z2241⟩,Z3505⟩,⟨⟨(R u12 Z564 12),(R Z5300 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6252,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7273,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),(R (R Z5429 u27 27) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u45 Z1888 45),Z6520,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R u63 Z2830 63),Z7607,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4328 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5037 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5776 u114 114),Z1118,Z1118⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6806,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5193 u26 26) u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,Z6028,Z1387,Z1387⟩,⟨(R Z2289 u100 100),(R Z6937 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3615⟩,⟨⟨Z652,(R Z5330 u26 26),Z652,Z652⟩,⟨Z1712,(R Z6321 u80 80),Z1712,Z1712⟩,⟨Z2623,Z7363,Z2623,Z2623⟩,Z3835⟩,⟨⟨(R Z913 u114 114),(R Z5477 u27 27),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1946 u46 46),Z6620,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2897,Z7707,Z2897,Z2897⟩,Z4405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4700 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,Z5544,Z1003,Z1003⟩,⟨Z1976,Z6700,Z1976,Z1976⟩,⟨(R u57 Z2936 57),Z7789,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z294,(R (R Z5079 u20 20) u26 26),Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z5814 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z6859,Z2183,Z2183⟩,Z3325⟩,⟨⟨(R Z489 u76 76),(R Z5229 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1490,Z6120,Z1490,Z1490⟩,⟨Z2401,(R Z7079 u80 80),Z2401,Z2401⟩,Z3710⟩,⟨⟨(R u7 Z714 7),(R (R Z5380 u26 26) u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u115 115),Z6404,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7461 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4934,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,Z5713,Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z6740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z7821,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5138 u20 20),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1220,(R Z5863 u115 115),Z1220,Z1220⟩,⟨Z2224,Z6882,Z2224,Z2224⟩,Z3443⟩,⟨⟨(R u12 Z551 12),Z5274,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1600 u96 96),Z6204,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2463,Z7239,Z2463,Z2463⟩,Z3763⟩,⟨⟨(R u12 Z771 12),(R (R Z5409 u26 26) u115 115),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u36 Z1834 36),Z6472,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2770,(R Z7486 u80 80),Z2770,Z2770⟩,(R (R Z4184 u20 20) u60 60)⟩⟩,⟨⟨⟨Z141,(R (R Z4964 u27 27) u60 60),Z141,Z141⟩,⟨Z1082,(R (R Z5745 u60 60) u115 115),Z1082,Z1082⟩,⟨Z2070,(R Z6764 u80 80),Z2070,Z2070⟩,⟨(R u57 Z3032 57),Z7850,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5175 u20 20),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5976,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2246 12),Z6900,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3521⟩,⟨⟨(R u45 Z603 45),(R (R Z5305 u60 60) u115 115),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u1 Z1666 1),Z6272,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7278,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3821⟩,⟨⟨(R u65 Z854 65),(R (R Z5458 u27 27) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1909,Z6576,Z1909,Z1909⟩,⟨Z2854,Z7622,Z2854,Z2854⟩,(R (R Z4346 u27 27) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5048 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5781 u60 60) u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z424 65),(R Z5199 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1391 u92 92),Z6040,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6955,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3644⟩,⟨⟨Z658,(R Z5336 u26 26),Z658,Z658⟩,⟨Z1729,(R Z6332 u80 80),Z1729,Z1729⟩,⟨Z2634,(R Z7410 u80 80),Z2634,Z2634⟩,Z3861⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5492 u27 27) u60 60),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1952,Z6636,Z1952,Z1952⟩,⟨(R (R Z2904 u54 54) u64 64),Z7729,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4535 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4603 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,(R (R Z5499 u27 27) u115 115),Z945,Z945⟩,⟨Z1957,Z6652,Z1957,Z1957⟩,⟨Z2914,Z7772,Z2914,Z2914⟩⟩,⟨⟨Z267,(R Z5059 u20 20),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5797 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z6834,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u63 Z3231 63)⟩,⟨⟨Z440,(R Z5205 u26 26),Z440,Z440⟩,⟨Z1450,Z6060,Z1450,Z1450⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z7008,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3656⟩,⟨⟨Z685,(R (R Z5367 u26 26) u114 114),Z685,Z685⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6345 u80 80),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u36 Z2669 36),(R Z7435 u80 80),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4716 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1015,Z5569,Z1015,Z1015⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z7798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5086 u20 20) u26 26) u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1172 71),(R Z5843 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z6865,Z2189,Z2189⟩,Z3372⟩,⟨⟨(R u12 Z497 12),Z5258,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1499,Z6148,Z1499,Z1499⟩,⟨(R u63 (R u45 Z2415 45) 63),(R Z7189 u80 80),(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,Z3719⟩,⟨⟨(R u7 Z723 7),(R (R Z5388 u26 26) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1823 36),Z6428,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2748,(R Z7466 u80 80),Z2748,Z2748⟩,(R (R Z4130 u20 20) u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4942 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,Z5721,Z1064,Z1064⟩,⟨(R u71 Z2023 71),(R Z6749 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7827,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5151 u20 20) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1230 u96 96),Z5890,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2234,Z6888,Z2234,Z2234⟩,Z3458⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5282,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R Z1605 u127 127),Z6224,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7262,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5420 u27 27),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1839 36),Z6489,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2812 126),Z7531,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4976,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1102 u54 54),Z5757,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2078 u100 100),(R Z6785 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3105⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5181 u20 20) u60 60) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6000,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u12 Z2255 12),Z6911,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3531⟩,⟨⟨Z628,(R (R Z5318 u26 26) u27 27),Z628,Z628⟩,⟨(R u65 Z1695 65),Z6292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z7290,Z2576,Z2576⟩,Z3827⟩,⟨⟨Z891,(R Z5466 u27 27),Z891,Z891⟩,⟨(R Z1923 u109 109),Z6596,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2875 u127 127),Z7656,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4358 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4675 u114 114) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u115 115),(R (R Z5504 u27 27) u60 60),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1966,Z6664,Z1966,Z1966⟩,⟨Z2923,Z7777,Z2923,Z2923⟩⟩,⟨⟨Z287,(R (R Z5068 u20 20) u115 115),Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R Z5802 u114 114) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u46 46),Z6851,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z476,(R Z5212 u27 27),Z476,Z476⟩,⟨Z1461,Z6080,Z1461,Z1461⟩,⟨(R (R u45 Z2321 45) u61 61),Z7059,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3674⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5371 u26 26) u60 60),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1773 36),Z6360,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z7453 u80 80),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4906 u20 20) u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1021 u92 92),(R Z5577 u115 115),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1995 7),Z6723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z7808,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5095 u20 20) u27 27),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5848 u60 60),Z1182,Z1182⟩,⟨Z2212,Z6869,Z2212,Z2212⟩,Z3384⟩,⟨⟨(R Z540 u76 76),Z5264,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6172,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7197 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3737⟩,⟨⟨(R u71 Z746 71),(R Z5400 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1827 36),Z6444,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2757,(R Z7472 u80 80),Z2757,Z2757⟩,(R (R Z4166 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4948 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,Z5734,Z1074,Z1074⟩,⟨(R u36 Z2042 36),Z6756,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7831,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5155 u20 20) u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5926,Z1235,Z1235⟩,⟨Z2238,Z6893,Z2238,Z2238⟩,Z3500⟩,⟨⟨(R u12 Z561 12),Z5294,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6240,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7266,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3789⟩,⟨⟨(R u1 Z830 1),(R (R Z5425 u27 27) u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u45 Z1876 45),Z6508,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨Z2825,Z7602,Z2825,Z2825⟩,(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨Z194,(R Z5010 u60 60),Z194,Z194⟩,⟨Z1108,Z5770,Z1108,Z1108⟩,⟨Z2083,(R Z6790 u80 80),Z2083,Z2083⟩,(R Z3121 u92 92)⟩,⟨⟨(R Z386 u80 80),(R Z5187 u20 20),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1381,Z6016,Z1381,Z1381⟩,⟨Z2271,Z6924,Z2271,Z2271⟩,Z3589⟩,⟨⟨(R Z649 u109 109),(R (R Z5323 u26 26) u27 27),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1703 65),(R Z6308 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u54 54),(R Z7300 u80 80),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3831⟩,⟨⟨Z902,(R Z5470 u27 27),Z902,Z902⟩,⟨Z1931,Z6612,Z1931,Z1931⟩,⟨Z2884,Z7697,Z2884,Z2884⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4695 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z5538,Z999,Z999⟩,⟨Z1973,Z6684,Z1973,Z1973⟩,⟨(R Z2929 u128 128),Z7785,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z291,(R (R (R Z5073 u20 20) u26 26) u27 27),Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5809 u60 60) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z6856,Z2175,Z2175⟩,Z3321⟩,⟨⟨Z486,Z5224,Z486,Z486⟩,⟨(R Z1472 u61 61),Z6104,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2391 126),(R Z7074 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3689⟩,⟨⟨(R u7 Z707 7),(R (R Z5377 u26 26) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6384,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2731,(R Z7458 u80 80),Z2731,Z2731⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4923,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,(R Z5582 u60 60),Z1041,Z1041⟩,⟨(R u71 Z2010 71),Z6732,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z7813,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5100 u20 20) u27 27) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1209,(R (R (R Z5855 u60 60) u114 114) u115 115),Z1209,Z1209⟩,⟨Z2221,Z6878,Z2221,Z2221⟩,Z3425⟩,⟨⟨(R u12 Z547 12),(R Z5271 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6188,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2454,Z7203,Z2454,Z2454⟩,Z3758⟩,⟨⟨(R Z754 u80 80),(R (R Z5405 u26 26) u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1831 36),Z6460,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2766,(R Z7482 u80 80),Z2766,Z2766⟩,(R (R Z4172 u20 20) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4955 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,(R (R Z5741 u60 60) u114 114),Z1078,Z1078⟩,⟨Z2058,Z6761,Z2058,Z2058⟩,⟨Z3018,Z7845,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5172 u20 20) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5964,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,Z3506⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5301 u60 60) u114 114),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6260,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2507,Z7274,Z2507,Z2507⟩,Z3806⟩,⟨⟨(R u65 Z847 65),(R Z5454 u27 27),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6524,Z1894,Z1894⟩,⟨(R u63 Z2836 63),Z7612,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4330 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5040 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5777 u60 60) u114 114),Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6809,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5194 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1388 u92 92),Z6030,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6938 u80 80),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3619⟩,⟨⟨Z653,(R Z5333 u26 26),Z653,Z653⟩,⟨(R u36 Z1723 36),(R Z6324 u80 80),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2630,Z7392,Z2630,Z2630⟩,Z3837⟩,⟨⟨(R Z914 u114 114),(R Z5478 u27 27),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6624,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7713,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4702 u60 60) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,(R Z5545 u114 114),Z1006,Z1006⟩,⟨Z1977,Z6704,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z7790,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R (R Z5081 u20 20) u26 26),Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R Z5838 u114 114) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,Z6860,Z2185,Z2185⟩,Z3326⟩,⟨⟨(R Z490 u76 76),(R Z5230 u115 115),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1495 u94 94),Z6124,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u45 Z2402 45),Z7137,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3712⟩,⟨⟨(R u7 Z716 7),(R Z5383 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1819 36),Z6408,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7462 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4935 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5714,Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z7822,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5139 u20 20),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1221,(R (R Z5864 u60 60) u115 115),Z1221,Z1221⟩,⟨Z2225,Z6884,Z2225,Z2225⟩,Z3445⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5275 u60 60),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6208,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2472,Z7247,Z2472,Z2472⟩,Z3775⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5410 u26 26) u60 60) u115 115),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u36 Z1835 36),Z6476,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2771,(R Z7487 u80 80),Z2771,Z2771⟩,(R Z4192 u26 26)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4968,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1087,(R Z5748 u60 60),Z1087,Z1087⟩,⟨Z2071,Z6766,Z2071,Z2071⟩,⟨(R u121 Z3047 121),Z7851,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5176 u20 20) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),Z5980,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2247 36),Z6903,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3522⟩,⟨⟨(R u45 Z606 45),Z5307,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u1 Z1672 1),Z6276,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z7284,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩,⟨⟨(R u65 Z856 65),(R (R Z5459 u27 27) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),Z6580,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2855,Z7624,Z2855,Z2855⟩,(R (R Z4350 u27 27) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5049 u60 60) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),Z5783,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6813,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z427 65),(R Z5201 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u92 92),(R Z6044 u80 80),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6978,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3645⟩,⟨⟨Z663,(R Z5337 u26 26),Z663,Z663⟩,⟨Z1743,(R Z6336 u80 80),Z1743,Z1743⟩,⟨Z2635,(R Z7411 u80 80),Z2635,Z2635⟩,Z3866⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5494 u27 27) u114 114) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1953,Z6640,Z1953,Z1953⟩,⟨Z2905,Z7731,Z2905,Z2905⟩,(R Z4536 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4614 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,(R (R Z5500 u27 27) u115 115),Z948,Z948⟩,⟨Z1959,Z6656,Z1959,Z1959⟩,⟨Z2916,Z7773,Z2916,Z2916⟩⟩,⟨⟨Z268,(R Z5062 u20 20),Z268,Z268⟩,⟨(R u7 Z1137 7),Z5798,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z6838,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z453 12),(R (R Z5206 u26 26) u60 60),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1455,Z6068,Z1455,Z1455⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z7023,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z696,(R (R Z5368 u26 26) u115 115),Z696,Z696⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6348 u80 80),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u36 Z2672 36),(R Z7439 u80 80),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4722 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1017 u92 92),(R Z5570 u60 60),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7799,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5088 u20 20) u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z5844 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6866,Z2198,Z2198⟩,Z3375⟩,⟨⟨(R Z519 u27 27),Z5259,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6152,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2432,(R Z7193 u80 80),Z2432,Z2432⟩,Z3722⟩,⟨⟨(R u7 Z725 7),(R (R Z5397 u26 26) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1824 36),Z6432,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2749,(R Z7467 u80 80),Z2749,Z2749⟩,(R (R Z4132 u20 20) u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4945 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5722,Z1070,Z1070⟩,⟨Z2024,Z6751,Z2024,Z2024⟩,⟨(R u121 Z2964 121),Z7828,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5152 u20 20) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u96 96),Z5898,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2235,Z6889,Z2235,Z2235⟩,Z3488⟩,⟨⟨(R u12 Z557 12),(R Z5283 u60 60),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6228,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2485,Z7263,Z2485,Z2485⟩,Z3784⟩,⟨⟨(R u1 Z817 1),(R Z5421 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1843 36),Z6492,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u126 Z2813 126),Z7538,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4292 u26 26) u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4977 u60 60),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1103,Z5758,Z1103,Z1103⟩,⟨(R Z2079 u100 100),(R Z6786 u80 80),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z366 71),(R (R Z5183 u20 20) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1339 u94 94),Z6004,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6912,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3534⟩,⟨⟨Z631,(R (R Z5320 u26 26) u27 27),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z6296 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u54 54),Z7292,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3828⟩,⟨⟨Z892,(R (R Z5467 u27 27) u114 114),Z892,Z892⟩,⟨Z1924,Z6600,Z1924,Z1924⟩,⟨(R (R Z2876 u115 115) u127 127),Z7658,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,(R Z4360 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4676 u114 114) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u115 115),(R (R Z5506 u27 27) u60 60),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1969,Z6668,Z1969,Z1969⟩,⟨(R Z2925 u128 128),Z7779,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z288,(R Z5069 u20 20),Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z5803 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z6852,Z2166,Z2166⟩,Z3318⟩,⟨⟨Z483,(R Z5213 u27 27),Z483,Z483⟩,⟨(R Z1469 u61 61),Z6084,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2386 126),Z7060,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3675⟩,⟨⟨(R Z703 u94 94),(R Z5373 u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,Z6368,Z1791,Z1791⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z7454 u80 80),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4914 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1022 u92 92),(R Z5578 u115 115),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1996 7),Z6725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z7809,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5096 u20 20) u27 27) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u32 Z1197 32),(R Z5850 u60 60),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2217,Z6874,Z2217,Z2217⟩,Z3385⟩,⟨⟨(R Z541 u76 76),(R Z5266 u60 60),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z6176 u80 80),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7198 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3738⟩,⟨⟨(R u71 Z748 71),(R (R Z5401 u26 26) u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1828 36),Z6448,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2758,(R Z7473 u80 80),Z2758,Z2758⟩,(R (R Z4168 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4949 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,(R Z5736 u60 60),Z1075,Z1075⟩,⟨Z2044,Z6757,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7842,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5158 u20 20),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5930,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z6894,Z2239,Z2239⟩,Z3501⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5295,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u32 Z1614 32),Z6244,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7267,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3801⟩,⟨⟨(R u65 Z840 65),(R (R Z5426 u27 27) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u45 Z1879 45),Z6512,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2826,Z7603,Z2826,Z2826⟩,(R Z4313 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5015 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R Z5772 u60 60),Z1109,Z1109⟩,⟨(R u57 Z2086 57),(R Z6791 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z387,(R (R Z5188 u20 20) u60 60),Z387,Z387⟩,⟨Z1384,Z6020,Z1384,Z1384⟩,⟨Z2274,Z6925,Z2274,Z2274⟩,Z3596⟩,⟨⟨(R Z650 u109 109),(R (R Z5324 u26 26) u27 27),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1704 65),(R Z6316 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z7323,Z2619,Z2619⟩,Z3832⟩,⟨⟨Z904,(R (R Z5471 u27 27) u60 60),Z904,Z904⟩,⟨Z1937,Z6614,Z1937,Z1937⟩,⟨Z2885,Z7701,Z2885,Z2885⟩,(R Z4403 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4696 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z5540 u60 60),Z1000,Z1000⟩,⟨Z1974,Z6688,Z1974,Z1974⟩,⟨(R Z2930 u128 128),Z7787,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z292,(R (R Z5074 u20 20) u26 26),Z292,Z292⟩,⟨(R u71 Z1158 71),Z5811,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z6857,Z2177,Z2177⟩,Z3322⟩,⟨⟨(R Z487 u76 76),Z5225,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1484,Z6108,Z1484,Z1484⟩,⟨(R u126 Z2393 126),(R Z7075 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨(R u7 Z710 7),(R Z5378 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6392,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2735,(R Z7459 u80 80),Z2735,Z2735⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4931 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z5584 u60 60),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z6733 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7816,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5110 u20 20) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,(R (R Z5858 u60 60) u114 114),Z1212,Z1212⟩,⟨Z2222,Z6879,Z2222,Z2222⟩,Z3427⟩,⟨⟨(R u12 Z548 12),(R Z5272 u115 115),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1590,Z6192,Z1590,Z1590⟩,⟨Z2459,Z7204,Z2459,Z2459⟩,Z3759⟩,⟨⟨Z762,(R (R (R Z5406 u26 26) u60 60) u114 114),Z762,Z762⟩,⟨(R u36 Z1832 36),Z6464,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2767,(R Z7483 u80 80),Z2767,Z2767⟩,(R Z4174 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4961 u27 27) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5743 u115 115),Z1079,Z1079⟩,⟨Z2059,Z6762,Z2059,Z2059⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7847,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5173 u20 20) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5968,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6898,Z2243,Z2243⟩,Z3517⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5303 u115 115),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6264,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 Z2509 57),Z7275,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3808⟩,⟨⟨(R u65 Z849 65),(R Z5455 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z6532,Z1898,Z1898⟩,⟨(R u63 Z2839 63),Z7613,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4334 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5045 u60 60) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5779 u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z421 65),(R Z5197 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u92 92),Z6032,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2291 u76 76),(R Z6939 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3620⟩,⟨⟨Z654,(R (R Z5334 u26 26) u114 114),Z654,Z654⟩,⟨(R u36 Z1724 36),(R Z6328 u80 80),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2631,(R Z7398 u80 80),Z2631,Z2631⟩,Z3840⟩,⟨⟨(R Z915 u114 114),(R (R Z5488 u27 27) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6628,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7723,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4703 u60 60) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1008,(R Z5549 u60 60),Z1008,Z1008⟩,⟨(R u7 Z1981 7),Z6708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z7791,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R (R (R Z5082 u20 20) u26 26) u114 114),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5839 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6861,Z2186,Z2186⟩,Z3331⟩,⟨⟨Z491,Z5231,Z491,Z491⟩,⟨(R Z1496 u94 94),Z6128,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z7145,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,Z3713⟩,⟨⟨(R u7 Z719 7),(R (R Z5384 u26 26) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1820 36),Z6416,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7463 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4103 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4937 u26 26) u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R Z5715 u60 60),Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z6743,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z7823,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5142 u20 20) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R (R Z5866 u60 60) u115 115),Z1224,Z1224⟩,⟨Z2226,Z6885,Z2226,Z2226⟩,Z3446⟩,⟨⟨(R u12 Z553 12),Z5278,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6212,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7257,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z5412 u26 26),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u36 Z1836 36),Z6480,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2800 126),(R Z7488 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4235 u115 115)⟩⟩,⟨⟨⟨Z179,Z4969,Z179,Z179⟩,⟨Z1088,(R Z5750 u60 60),Z1088,Z1088⟩,⟨Z2072,(R Z6780 u80 80),Z2072,Z2072⟩,⟨(R u121 Z3048 121),Z7852,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5178 u20 20) u114 114) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),Z5984,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),Z6905,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3524⟩,⟨⟨(R u45 Z609 45),(R Z5308 u60 60),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u65 Z1689 65),Z6280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z7285,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3824⟩,⟨⟨Z864,(R Z5460 u27 27),Z864,Z864⟩,⟨Z1920,Z6584,Z1920,Z1920⟩,⟨(R (R Z2872 u115 115) u127 127),Z7630,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,(R (R Z4351 u27 27) u115 115)⟩⟩,⟨⟨⟨Z247,(R Z5054 u60 60),Z247,Z247⟩,⟨(R Z1128 u94 94),(R Z5784 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u109 109),Z6817,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5202 u26 26) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z6048,Z1393,Z1393⟩,⟨(R u45 Z2306 45),Z6988,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3649⟩,⟨⟨(R Z675 u46 46),(R (R Z5338 u26 26) u60 60),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1756,(R Z6340 u80 80),Z1756,Z1756⟩,⟨Z2637,(R Z7415 u80 80),Z2637,Z2637⟩,Z3868⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5495 u27 27) u114 114),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1954,Z6641,Z1954,Z1954⟩,⟨Z2907,Z7769,Z2907,Z2907⟩,(R Z4548 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31123 ok31123)
