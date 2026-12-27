import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s11152 : Store4 := (node (node (node (node (node (lf 548869) (lf 114912724082829) (lf 125355869110316) (lf 548869)) (node (lf 10134659219) (lf 6241820701) (lf 1130514567479771162) (lf 10134659219)) (node (lf 15436406946) (lf 1728691) (lf 15436406946) (lf 15436406946)) (node (lf 12684992669) (lf 3227975) (lf 12684992669) (lf 12684992669))) (node (node (lf 10000343173) (lf 14966989007) (lf 125359358771296) (lf 10000343173)) (node (lf 1294487) (lf 843875) (lf 138003608813606) (lf 1294487)) (node (lf 97318390243469) (lf 2056379) (lf 97318390243469) (lf 97318390243469)) (node (lf 17248559295) (lf 3490145) (lf 17248559295) (lf 17248559295))) (node (node (lf 112711552868493) (lf 14295916691) (lf 1130512367248523272) (lf 112711552868493)) (node (lf 86322065875085) (lf 66527500755045) (lf 1130534360165761072) (lf 86322065875085)) (node (lf 12819243183) (lf 3318163) (lf 12819243183) (lf 12819243183)) (node (lf 15369609413) (lf 3441021) (lf 15369609413) (lf 15369609413))) (node (node (lf 113261375897744) (lf 991321) (lf 1130534357749841932) (lf 113261375897744)) (node (lf 123158188507280) (lf 909415) (lf 138003609157712) (lf 123158188507280)) (node (lf 12550824083) (lf 3309863) (lf 12550824083) (lf 12550824083)) (node (lf 1044953874766020804) (lf 1409068) (lf 1044953874766020804) (lf 1044953874766020804)))) (node (node (node (lf 1335429) (lf 1062963875027697804) (lf 126456320278586) (lf 1335429)) (node (lf 10403111059) (lf 123160269275294) (lf 1130494776941264932) (lf 10403111059)) (node (lf 102816082665643) (lf 2007253) (lf 102816082665643) (lf 102816082665643)) (node (lf 4228341791) (lf 3342673) (lf 4228341791) (lf 4228341791))) (node (node (lf 11074117765) (lf 16040714443) (lf 136354877866086) (lf 11074117765)) (node (lf 3959660571) (lf 57731139264549) (lf 1130507971483648042) (lf 3959660571)) (node (lf 8707709976289488437388) (lf 2056429) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 17248559281) (lf 3391859) (lf 17248559281) (lf 17248559281))) (node (node (lf 774704907479523460) (lf 117112149942421) (lf 1130531058946473992) (lf 774704907479523460)) (node (lf 1302683) (lf 16712016101) (lf 1130512370872401982) (lf 1302683)) (node (lf 16040452267) (lf 3178765) (lf 16040452267) (lf 16040452267)) (node (lf 125908377247941) (lf 3383707) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 3288473609) (lf 16711885013) (lf 138000119021610) (lf 3288473609)) (node (lf 11476967587) (lf 16040706222) (lf 118759605059672) (lf 11476967587)) (node (lf 20669825044) (lf 3375413) (lf 20669825044) (lf 20669825044)) (node (lf 1663051) (lf 1736788) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1597603) (lf 5436465227) (lf 125357211287616) (lf 1597603)) (node (lf 5704491029) (lf 193520556802136) (lf 1130514568150859812) (lf 5704491029)) (node (lf 102266259726498) (lf 206716307046488) (lf 102266259726498) (lf 102266259726498)) (node (lf 105565935485086) (lf 3359063) (lf 105565935485086) (lf 105565935485086))) (node (node (lf 1122313) (lf 1712209) (lf 1130488177992351752) (lf 1122313)) (node (lf 86871888846994) (lf 9003056068993060733092) (lf 1130517867088445482) (lf 86871888846994)) (node (lf 7449485359) (lf 3129454) (lf 7449485359) (lf 7449485359)) (node (lf 13624713411) (lf 3424633) (lf 13624713411) (lf 13624713411))) (node (node (lf 647199) (lf 1098995421161226388) (lf 1130494775330652172) (lf 647199)) (node (lf 10671579287) (lf 1941613) (lf 1130534361105285182) (lf 10671579287)) (node (lf 11215908654132681342992) (lf 3244303) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1630279) (lf 3539327) (lf 1630279) (lf 1630279))) (node (node (lf 1187981) (lf 23220420634) (lf 16846143638) (lf 1187981)) (node (lf 15235113123) (lf 2023651) (lf 15235113123) (lf 15235113123)) (node (lf 16644571321) (lf 3522869) (lf 16644571321) (lf 16644571321)) (node (lf 13826097355) (lf 2031736) (lf 13826097355) (lf 13826097355)))) (node (node (node (lf 4630585349) (lf 7449731147) (lf 125358016593996) (lf 4630585349)) (node (lf 117108525670533) (lf 17248821457) (lf 1130500274633703462) (lf 117108525670533)) (node (lf 26941055082509) (lf 141303956185305) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953575613) (lf 3440987) (lf 12953575613) (lf 12953575613))) (node (node (lf 9887652997286160605188) (lf 123709085573325) (lf 1130500272620437512) (lf 9887652997286160605188)) (node (lf 1286173) (lf 61029808136231) (lf 1130512369932877872) (lf 1286173)) (node (lf 7449468967) (lf 141303889002688) (lf 7449468967) (lf 7449468967)) (node (lf 1613893) (lf 3219847) (lf 1613893) (lf 1613893))) (node (node (lf 1695889) (lf 8120901717) (lf 1130512367516958732) (lf 1695889)) (node (lf 12953297041) (lf 15906676941) (lf 1130534361642156102) (lf 12953297041)) (node (lf 106114751766673) (lf 3195163) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564253833) (lf 112160655638556) (lf 14564253833) (lf 14564253833))) (node (node (lf 1450129) (lf 761885) (lf 1130500273828397082) (lf 1450129)) (node (lf 125905692565637) (lf 2056403) (lf 125905692565637) (lf 125905692565637)) (node (lf 9224227824150619963546) (lf 3440961) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 44535388921869) (lf 8412634126500250615852) (lf 44535388921869) (lf 44535388921869))))) (node (node (node (node (lf 548899) (lf 112713566560397) (lf 126455380754476) (lf 548899)) (node (lf 10403094675) (lf 6241755165) (lf 1130517866014703642) (lf 10403094675)) (node (lf 1400875) (lf 9224480056518695862450) (lf 1400875) (lf 1400875)) (node (lf 1564735) (lf 3293511) (lf 1564735) (lf 1564735))) (node (node (lf 11074084997) (lf 16040730831) (lf 126458870415456) (lf 11074084997)) (node (lf 18791202836) (lf 15504023779) (lf 1130534359494672422) (lf 18791202836)) (node (lf 8707709976289488486564) (lf 893021) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12953559225) (lf 3514795) (lf 12953559225) (lf 12953559225))) (node (node (lf 112710479093893) (lf 116562394103954) (lf 1130514566271811592) (lf 112710479093893)) (node (lf 10537312397) (lf 136904835916005) (lf 138002266783818) (lf 10537312397)) (node (lf 16040468655) (lf 3449251) (lf 16040468655) (lf 16040468655)) (node (lf 13758931077) (lf 3506557) (lf 13758931077) (lf 13758931077))) (node (node (lf 1140957193) (lf 66526963769429) (lf 1130496974890811412) (lf 1140957193)) (node (lf 123158188490896) (lf 909391) (lf 1130534362313244752) (lf 123158188490896)) (node (lf 2523172) (lf 3195179) (lf 2523172) (lf 2523172)) (node (lf 972891882010476680) (lf 1523770) (lf 972891882010476680) (lf 972891882010476680)))) (node (node (node (lf 1597573) (lf 1062962225558880396) (lf 8486421113790339317824) (lf 1597573)) (node (lf 14161207443) (lf 14966964382) (lf 1130496975964553252) (lf 14161207443)) (node (lf 95669055742114) (lf 16712130791) (lf 95669055742114) (lf 95669055742114)) (node (lf 105565935583406) (lf 3391829) (lf 105565935583406) (lf 105565935583406))) (node (node (lf 11074183301) (lf 14966972615) (lf 1130480481410842632) (lf 11074183301)) (node (lf 3959676955) (lf 128108474179749) (lf 1130511270018580522) (lf 3959676955)) (node (lf 3288719403) (lf 2056381) (lf 3288719403) (lf 3288719403)) (node (lf 9445602264933595545776) (lf 3252619) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 918828892453707908) (lf 1098997070630109380) (lf 1130534357481406472) (lf 918828892453707908)) (node (lf 1302679) (lf 7449894987) (lf 1130514569895690302) (lf 1302679)) (node (lf 12819226791) (lf 3195149) (lf 12819226791) (lf 12819226791)) (node (lf 117111747289221) (lf 3408255) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 5435957257) (lf 16711950553) (lf 138001461198910) (lf 5435957257)) (node (lf 12013838499) (lf 3031138) (lf 1071978767440527386) (lf 12013838499)) (node (lf 2539582) (lf 3391797) (lf 2539582) (lf 2539582)) (node (lf 5167996995) (lf 1835104) (lf 5167996995) (lf 5167996995)))) (node (node (node (lf 106663500726404) (lf 5436465223) (lf 8265096220299510841420) (lf 106663500726404)) (node (lf 696341) (lf 15101321433) (lf 1130517866685792292) (lf 696341)) (node (lf 1417261) (lf 25233924200) (lf 1417261) (lf 1417261)) (node (lf 105015844126878) (lf 3424599) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 145136608681988) (lf 12396644407632502292496) (lf 1130493675550572552) (lf 145136608681988)) (node (lf 102265185861787) (lf 9003074083391570215076) (lf 138003608846378) (lf 102265185861787)) (node (lf 4228243499) (lf 3129406) (lf 4228243499) (lf 4228243499)) (node (lf 13624729795) (lf 3449251) (lf 13624729795) (lf 13624729795))) (node (node (lf 1216014783430770704) (lf 1098997070629994644) (lf 1130496974353940492) (lf 1216014783430770704)) (node (lf 12819095707) (lf 893029) (lf 1130514570298343492) (lf 12819095707)) (node (lf 1369121227842879504) (lf 3293455) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1468229558850871362) (lf 123155772080156) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 11879456909) (lf 794717) (lf 138004682424430) (lf 11879456909)) (node (lf 1351717) (lf 2023635) (lf 1351717) (lf 1351717)) (node (lf 34638576050203) (lf 3359031) (lf 34638576050203) (lf 34638576050203)) (node (lf 13691871426) (lf 7527109346167288709164) (lf 13691871426) (lf 13691871426)))) (node (node (node (lf 2483134469) (lf 7449731143) (lf 126457528238156) (lf 2483134469)) (node (lf 85771907383428) (lf 1153045214564909264) (lf 1130507971215212582) (lf 85771907383428)) (node (lf 97318390292645) (lf 9445854497302812360920) (lf 97318390292645) (lf 97318390292645)) (node (lf 106115691389105) (lf 3490139) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 9887797112474236461060) (lf 15101206733) (lf 138001058430984) (lf 9887797112474236461060)) (node (lf 15944730714125) (lf 9076870068535266394310) (lf 1130514568956166192) (lf 15944730714125)) (node (lf 7449600047) (lf 3187075) (lf 7449600047) (lf 7449600047)) (node (lf 125907840311491) (lf 3375485) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 1433759) (lf 729173) (lf 1130514566540247052) (lf 1433759)) (node (lf 15101075613) (lf 15906676909) (lf 1130517869235929162) (lf 15101075613)) (node (lf 97318457409680) (lf 3490077) (lf 97318457409680) (lf 97318457409680)) (node (lf 15638143173) (lf 116558702215196) (lf 15638143173) (lf 15638143173))) (node (node (lf 1712273) (lf 6510321749) (lf 1130507970409906202) (lf 1712273)) (node (lf 94569074278532) (lf 2056371) (lf 94569074278532) (lf 94569074278532)) (node (lf 9224218816401005428890) (lf 3522881) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 42336231399437) (lf 112161729380396) (lf 42336231399437) (lf 42336231399437))))) (node (node (node (node (lf 1161964990027153412) (lf 1062963875027697860) (lf 136350985551916) (lf 1161964990027153412)) (node (lf 12013707411) (lf 15034212558) (lf 138003608715290) (lf 12013707411)) (node (lf 3959791659) (lf 2040053) (lf 3959791659) (lf 3959791659)) (node (lf 532543) (lf 3178833) (lf 532543) (lf 532543))) (node (node (lf 13221568645) (lf 13893198023) (lf 136354475212896) (lf 13221568645)) (node (lf 1269787) (lf 15369789635) (lf 1130500274902138922) (lf 1269787)) (node (lf 8707709976289488486540) (lf 25502253148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12953559217) (lf 3391851) (lf 12953559217) (lf 12953559217))) (node (node (lf 112711552835717) (lf 1531274456747122756) (lf 1130517864806744072) (lf 112711552835717)) (node (lf 846763051944411276) (lf 15638257893) (lf 16846143672) (lf 846763051944411276)) (node (lf 11745452199) (lf 3383707) (lf 11745452199) (lf 11745452199)) (node (lf 15369674949) (lf 3539325) (lf 15369674949) (lf 15369674949))) (node (node (lf 3288473613) (lf 15101272277) (lf 1130534358286712852) (lf 3288473613)) (node (lf 1335331) (lf 16040902862) (lf 138004683014254) (lf 1335331)) (node (lf 2523156) (lf 3309867) (lf 2523156) (lf 2523156)) (node (lf 1044949476048404616) (lf 1572928) (lf 1044949476048404616) (lf 1044949476048404616)))) (node (node (node (lf 1335443) (lf 1062963875027648652) (lf 116561118134336) (lf 1335443)) (node (lf 1220629) (lf 1843297) (lf 1130507971080994852) (lf 1220629)) (node (lf 102266259734699) (lf 16645021926) (lf 102266259734699) (lf 102266259734699)) (node (lf 105565935583390) (lf 3490133) (lf 105565935583390) (lf 105565935583390))) (node (node (lf 13221666949) (lf 16040714439) (lf 1130484879457419272) (lf 13221666949)) (node (lf 10404224882845128286226) (lf 9003074085041039229124) (lf 1130512369530224682) (lf 10404224882845128286226)) (node (lf 3288719399) (lf 2105581) (lf 3288719399) (lf 3288719399)) (node (lf 4765294659) (lf 3375481) (lf 4765294659) (lf 4765294659))) (node (node (lf 253969) (lf 1098997070630109332) (lf 1130488178260787212) (lf 253969)) (node (lf 1564831) (lf 7449698347) (lf 1130517868430622782) (lf 1564831)) (node (lf 16040452263) (lf 3162383) (lf 16040452263) (lf 16040452263)) (node (lf 125907840311429) (lf 3441023) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 5436219409) (lf 6241738779) (lf 138001998069830) (lf 5436219409)) (node (lf 15235063971) (lf 2056437) (lf 15235063971) (lf 15235063971)) (node (lf 1573049) (lf 3424565) (lf 1573049) (lf 1573049)) (node (lf 630859) (lf 1867876) (lf 630859) (lf 630859)))) (node (node (node (lf 872488965) (lf 7449747535) (lf 116561923440716) (lf 872488965)) (node (lf 5704491029) (lf 15101321425) (lf 1130534359360454692) (lf 5704491029)) (node (lf 26941055131685) (lf 25233924184) (lf 26941055131685) (lf 26941055131685)) (node (lf 1581121) (lf 3359067) (lf 1581121) (lf 1581121))) (node (node (lf 9664798852) (lf 1513254010252525584) (lf 1130494775062216712) (lf 9664798852)) (node (lf 102265051635858) (lf 9003074085041038983332) (lf 1130534359763107882) (lf 102265051635858)) (node (lf 7449468971) (lf 17249018049) (lf 7449468971) (lf 7449468971)) (node (lf 14161633475) (lf 3539321) (lf 14161633475) (lf 14161633475))) (node (node (lf 1302673) (lf 2801752) (lf 1130500272888872972) (lf 1302673)) (node (lf 12953313437) (lf 893005) (lf 1130514570432561222) (lf 12953313437)) (node (lf 1369129474381430800) (lf 3326223) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 126457663250626) (lf 1277980) (lf 126457663250626) (lf 126457663250626))) (node (node (lf 1187977) (lf 761941) (lf 1130494776270176282) (lf 1187977)) (node (lf 6778363941) (lf 2023603) (lf 6778363941) (lf 6778363941)) (node (lf 9224227824150620029098) (lf 3424567) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13826089154) (lf 7822338316140471222316) (lf 13826089154) (lf 13826089154)))) (node (node (node (lf 4630618117) (lf 14027448523) (lf 136353133035596) (lf 4630618117)) (node (lf 116558232961156) (lf 1859683) (lf 1130514568285077542) (lf 116558232961156)) (node (lf 97318390292621) (lf 9445854497302812360888) (lf 97318390292621) (lf 97318390292621)) (node (lf 12953575609) (lf 3318163) (lf 12953575609) (lf 12953575609))) (node (node (lf 9887797121270329483268) (lf 14027432081) (lf 1130507969201946632) (lf 9887797121270329483268)) (node (lf 1279072873654468628) (lf 9076870067985174806694) (lf 1130517867491098672) (lf 1279072873654468628)) (node (lf 11879702699) (lf 3195139) (lf 11879702699) (lf 11879702699)) (node (lf 125908377182403) (lf 3391869) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 1695903) (lf 8120967257) (lf 1130517865075179532) (lf 1695903)) (node (lf 105563720745104) (lf 15906480301) (lf 138003609108554) (lf 105563720745104)) (node (lf 105564995960976) (lf 3162407) (lf 105564995960976) (lf 105564995960976)) (node (lf 15638143185) (lf 123155772080156) (lf 15638143185) (lf 15638143185))) (node (node (lf 14027202705) (lf 6510321741) (lf 1130511268944838682) (lf 14027202705)) (node (lf 1324114368627269666) (lf 1859795) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12685107357) (lf 3547567) (lf 12685107357) (lf 12685107357)) (node (lf 44535388872717) (lf 9150503889449974857772) (lf 44535388872717) (lf 44535388872717))))) (node (node (node (node (lf 1204357) (lf 936861435992506508) (lf 8486421110491804434490) (lf 1204357)) (node (lf 14161191059) (lf 15034212510) (lf 1130534358689366042) (lf 14161191059)) (node (lf 10994520702001000833058) (lf 2007269) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 516155) (lf 3211601) (lf 516155) (lf 516155))) (node (node (lf 10000375941) (lf 14966972619) (lf 136354743648356) (lf 10000375941)) (node (lf 1946378259) (lf 15369789603) (lf 138001058709546) (lf 1946378259)) (node (lf 8707709974640019669132) (lf 2105595) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12953526449) (lf 3359091) (lf 12953526449) (lf 12953526449))) (node (node (lf 112711552966797) (lf 1531274456747122708) (lf 138003608567816) (lf 112711552966797)) (node (lf 4228112411) (lf 16712016103) (lf 138004682702958) (lf 4228112411)) (node (lf 12819226795) (lf 3178761) (lf 12819226795) (lf 12819226795)) (node (lf 14295801989) (lf 3359103) (lf 14295801989) (lf 14295801989))) (node (node (lf 5435957261) (lf 136904298930389) (lf 137999045279770) (lf 5435957261)) (node (lf 2886000675) (lf 16040902830) (lf 101165137297428) (lf 2886000675)) (node (lf 20669825044) (lf 3178801) (lf 20669825044) (lf 20669825044)) (node (lf 1044953874766004360) (lf 1671244) (lf 1044953874766004360) (lf 1044953874766004360)))) (node (node (node (lf 1597587) (lf 1695823) (lf 123158187999296) (lf 1597587)) (node (lf 237589) (lf 1585320401323098192) (lf 1130512369127571492) (lf 237589)) (node (lf 102266125508770) (lf 2039929) (lf 102266125508770) (lf 102266125508770)) (node (lf 864796144299262110) (lf 3539285) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 13221798021) (lf 16040845519) (lf 137998776729608) (lf 13221798021)) (node (lf 102814874558611) (lf 9003074085041039229092) (lf 1130514568553513002) (lf 102814874558611)) (node (lf 4228259887) (lf 1153058959936815292) (lf 4228259887) (lf 4228259887)) (node (lf 5033746499) (lf 3408249) (lf 5033746499) (lf 5033746499))) (node (node (lf 385055) (lf 9002984002601856041108) (lf 1130493675819008012) (lf 385055)) (node (lf 1826975) (lf 1630363545496207434) (lf 138003609010238) (lf 1826975)) (node (lf 16040583343) (lf 3211535) (lf 16040583343) (lf 16040583343)) (node (lf 125908377182341) (lf 3506559) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 9731940489) (lf 23220420682) (lf 138002266505290) (lf 9731940489)) (node (lf 11476983971) (lf 2056439) (lf 11476983971) (lf 11476983971)) (node (lf 2031801) (lf 3506485) (lf 2031801) (lf 2031801)) (node (lf 647243) (lf 1884262) (lf 647243) (lf 647243)))) (node (node (node (lf 2483101701) (lf 5302214727) (lf 123158993305676) (lf 2483101701)) (node (lf 117108525670547) (lf 15101272273) (lf 1130496976098770982) (lf 117108525670547)) (node (lf 26941055131661) (lf 206716307046488) (lf 26941055131661) (lf 26941055131661)) (node (lf 21475369022) (lf 3391835) (lf 21475369022) (lf 21475369022))) (node (node (lf 1155085) (lf 1513262256791076880) (lf 1130496974085505032) (lf 1155085)) (node (lf 102265185853586) (lf 1892455) (lf 1130507971886301232) (lf 102265185853586)) (node (lf 4228243495) (lf 17248821441) (lf 4228243495) (lf 4228243495)) (node (lf 15235375299) (lf 3187075) (lf 15235375299) (lf 15235375299))) (node (node (lf 1433745) (lf 1777753) (lf 1130507969470382092) (lf 1433745)) (node (lf 15100797085) (lf 892973) (lf 1130517868967493702) (lf 15100797085)) (node (lf 106114751783085) (lf 3408153) (lf 106114751783085) (lf 106114751783085)) (node (lf 13356277897) (lf 7527046286976412385308) (lf 13356277897) (lf 13356277897))) (node (node (lf 11879456905) (lf 761933) (lf 1130496975293464602) (lf 11879456905)) (node (lf 125905692565667) (lf 2056419) (lf 125905692565667) (lf 125905692565667)) (node (lf 9224227824150620029082) (lf 3350935) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1679437) (lf 8265060173910305767468) (lf 1679437) (lf 1679437)))) (node (node (node (lf 9463472261) (lf 14027448519) (lf 123159530176596) (lf 9463472261)) (node (lf 10604437650) (lf 827491) (lf 1130517866820010022) (lf 10604437650)) (node (lf 95119232770189) (lf 9445854497302812229816) (lf 95119232770189) (lf 95119232770189)) (node (lf 12953575601) (lf 3440993) (lf 12953575601) (lf 12953575601))) (node (node (lf 112710479126669) (lf 14295916739) (lf 1130511267736879112) (lf 112710479126669)) (node (lf 10537361549) (lf 1908841) (lf 138003608895536) (lf 10537361549)) (node (lf 11879702695) (lf 3252619) (lf 11879702695) (lf 11879702695)) (node (lf 14295867589) (lf 3416479) (lf 14295867589) (lf 14295867589))) (node (node (lf 1695919) (lf 794713) (lf 138003608600588) (lf 1695919)) (node (lf 123158188507292) (lf 1957999) (lf 1130534361910591562) (lf 123158188507292)) (node (lf 12550824099) (lf 3227943) (lf 12550824099) (lf 12550824099)) (node (lf 15638077577) (lf 125354795368476) (lf 15638077577) (lf 15638077577))) (node (node (lf 1812111379) (lf 6510321693) (lf 1130512368456482842) (lf 1812111379)) (node (lf 11678310562) (lf 1859763) (lf 11678310562) (lf 11678310562)) (node (lf 12953559213) (lf 3162439) (lf 12953559213) (lf 12953559213)) (node (lf 114912724082885) (lf 123156845821996) (lf 114912724082885) (lf 114912724082885))))))
set_option maxRecDepth 524288 in
private def p11152 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4fc03041d38af6089c0e9444f89f611721d2c56309f6136c16684e286bf13ec25e423589f6117408e84b083a7029c035806300d215ec110815309b612f422e811d059a12c2053c57b0a1e14642bd850f014e083c1454133845608bc26c40a78af6143c14580a70266031c02981d3059a0d341db83850af6088426d84f704690a562a4840883a715ec14a81d309be0d26117833d829a0ba214ac0a70266031c029835107560d7c1a783b906c605cc0e9849d01ce041c29c82d705420b3c1d283bf07960cc2119c22f0ac5074e0538133018e014c1a683b7070a15ec0e981ed01f9074e287828b02a7088411784e281fb157c11940a78af6029c2878518814f15ec287857f0a76135c09d80c70af6014c1a683b7070a029c09080fd0a1e0a2a07ec2210ada12c2072c28d046d029e26b813b018e15ec0e9800501ca15ec063813b00a6143c053850f06420434089818d069a0edc1b3813b02a612e2072c13b018e005e029850f0072005c053c05f0515005e1a683b7068e0c8408880e90912005c01940398a1e0c8415c828b00be044407280fc800b014c2bd850f064204f42b0811d021a044408980e5000a063426a834f07720cf41a683b70692123c22c8017014d0016029834f07720cf41a683b7069200e400b8295093a11440d78004852b0ae407e4039869e0ee419e834d076e0d24248844f035e0054002c0050071074e09d80c700a60d441d583810a1e12bc24b81d3031a12b20e9c50f0572074c14a84b089af15ec2bf850f09ae14ee0c6834089af12d409081830ace031c029834d076e0d1c28783210066005400b828b08c2125402f853a842f085c26a84ad042215c426b4217842e084c257857109b504be0978137093115fe287857d845e0a2a2bdc50f014211c208ec13d023907ae16684b2814f15ec01c81eb000b029c00244d1833a13422bdc015007915e602c815c83a708440d781d288ab01a403184548aef053c0c9457584520ba22b9c32102920444008822903e915c6111814905d115be24084868adb157c11b456b859a13021a0c34109b2085c26f456988ee039c07e45678ace04e409d849a8acf128c09b84d08a1f032c067847081fb143c07e43a9877e0ea4175454b80ba016c174439d864205042a5435386a6041c1b2c39d06c915962b284868ac303a42b0456582e612d204fc0cb013d0476190811d0219158e0a182e887070e0c02945618642046c087454186560ca41908129024e04f40884121864203ba039c073024215021bcc19f08f105161d8837881df03bc0a281108abf0a34142455d8626156e19283af077e0ef22acc02101c50e5e1df839687630ecc1d8447b86a6014a235c47b011211aa1c5c3bf07150ade29c82b705c90346265821909a102260688088804f01c4013448188ee0b342404557845e0ba22aac22300c1152e069819289170174174433b8916152c229418b8262014c1a6833b06ce062a292c14706420434089852483170c840c5448b8232045c2454553888613fc220418b831615460ca81548a9f01b4029454d80f60a5c070454b822a113a2a4c49d05721352286c50d02a5151e23a8481057213fc23f454580da13ec24f44f585d60c9427a83a6868b0d14199454389ae063427045418052012229fc0ab08110e0e1a683b706910dfe00f804886c30cac00f80210189000e00a8001006603f41a3800306760dfc0e94201843a08021a0c21904361352000c35d06c20cec1a083470706000219fc52b02620c8423b84ad086e086c20480ab00a60d341a8833b067e0d1c1c08001800200ca29ec05303a60d441d583808a77047c086410582620c8429d8215081204140a9836706760d341ae80530a7202ac23a453b893e135c29c821b06c20d041c181d3035e146426d453981ce03f229bc2b903a514d600681108a67051c088453189f612ca297c06d042a0542296c21d00c1000600081d28a5701b40348444804f030c013414b82960c8406681928a530c840cd818a8a4f051c0c94525825a0c840a881950315148e0a581928a4302fc28b451f833e146e19583290642049409481470a351476094851b81d2044228cc2270515067e06683210282067c0c74517864202ca037c06f006914560698508840308040f84513803e00d2288c3cb077e0e92287c36100a60d041a94089864202220cec4c7064206740c54089811202da0a8c1510a1b014c1b383b706990f1e036815106ce0cec1a680530422084c1e34027804e01221e3c4d909fe137a1a2c3c7068a0eee1dd83248a170be417681c50495142619080b6831b08ac145418b831a016c0c543c1861206fc1254395807e08321b5c3bf06d50e4619d8385046903b6076801286e70f241b9436d82ca0c941e0836c86eb0f241ca434386860dd40b5417987920e42085c32102ee05e40af810a84ab097c12a450785b20724102439f86220a3c1d883b3073d1416183824a81d703ac074817a8a0705dc0bd80e90a03051c08544ff844a06cc0fa417b864205ea27ec17f065d0f061d983c081db03ac076830281c701d401a40df81c6015406f429980f2069c0ae428785320cba142c28700ba0a1227dc0cf052b0a54110828889f3060419744f784ee07b416a826f84de0c941ca84f587920eea279c27304e113c61e483c689df098418a40ff829a03fa276c27304dd) (ReplayFast.packedGroup 6 0x8c02a80678012007c2a0810e80ab000401a843880a300a40f584e480930c8402f8153021a044c1e3403186560ca4190851d021900a601880290292122a018c3290656006c01481490642043408880e9025201c40048061045e01bc02640298a96006c09780c7000200a4221849d095e039c0b98003095e12ec000844306560ca4190812508b6045c032810706c60ee41a7805309ba13ec26d820904260fcc26a81fd03ae134a014c01b005213ec29880310092000c027c4fb009901260b9801b025e031c22f811700ca07bc250805301ce0d4a018c4fb097d00a600d80290afa00c201cc2110a9d00c60018030806701fc056403186560ca40928209096605cc22f84e1064207e41f98117097d008e01180e2805304bc0638001086a111421b843900da08440b980e700a60d3c1dc835906c6041c0898117022a10ac2198029004e01c4216804900fe02e4056401b803600c400d80cf003601742b1805500b60c84019804d009e12ca018c0cb08dd006e00d800100a210c200dc01b0002014421e401b80720c84018813d021a044c08e8561018e019c03480510002006c221406980fa087c030405180620c8409e80510221006e000844b0432006a033c321006204f40888561023a04340898039018e01441a080010886006c026807d04420182028c077007901360008446807300c4026822d00b20c8409e8111000200e401e843c809b04f41744039807204e4018813d06420434089811d0ac2040c10b804d0ac60164190813d009f00f4088404d8002006c221403d801200d200dc001086a1114219842b026e006c0fc806700770e0c01e4039807208cc07e4039846600ea002c00501b900c6050846f006202840cd4033859a1392018c0a1046611c200ac001085d00161b080348007007c03740018642143c00185230006143c1908031000202dc00780a703e9000600180050a1e0c84000852708ed00060028475006213fc23f81e9002a0144026804f000600cc0ce8547000214e2019c003029e15d2018c0030a1e0c8401980b7001a14cc19080330a1e02dc003800d0062000c0e981890a42146c1f080fb067500ce001850f0642149c001850f064200ca00ac0030072052c00a403980d2000a00ac06b0a1e0c8400a80b7001e07d402f8038802b01ac01884ff0006001423a847f08f204b400a819d04360ae4292856880d7000c035806980d20e7411a406980d2000c002837880d701ac001810505c60672082c06b041e063a035c031000600e40a3814f0312062c0ce40398642143c0c98002806715dc0994031833e000e002800308d50066114833c8007000c002850f0a3203f200ac0050a1e08a42b981f5001e06c4284847d08f211d423b801900d200cc1a383b706ba0ada001c003000a143c018808901fa0634236400383a6000c01c8121026608d4099808903a20d040f1846f0a1e0a2c044850f0a2e02e40828469002a0b3403541e38266022426e819b83c611ca0c4c4bb0ad6129201cc1d30006159c01c8201033500e60e882ef05ee0af41a08005090e04cc23a82b90072062401b4039800a11e403480390909063e287828b031e088c287828b044d08d6287852108a9074e0c7819b8a1e0a2c0e94003800a000c2354031800a143c23f818d0909000e001850f0516000c002850f006207d40078509090900c60cd80030a1e00c409e84b309ca0b3426e4227800a1212111c08908e104ce002856e8007000c0e9810580be001428783210442054c113848309b602dc166800d022212c2001c005000603f402f850f026606341138105059a1352001c19b00060806190805f0a1e02dc00681110112074c113847308de078e166846883a7001407e413b80a60e441a6406b8a421182001c005090e000c09081d280070014243813b00d6083c23a82b90006074e24082270909000e002811d000611320cdc14305d2063e002822f01f904e61118562820b0014287832108fe12b429a80b681fb11c40448484814f017c0c94063818e005c01dc0c7099d00c603c8060800b15ec031800500d201ac00b819f06bd00162bd850f000a0a2a00bc4fb09990016031857b05ee0bbc115822f09a20014264814b057a0b841f7400580c615ec11784d10456088417b82ef000a13340a5849f057a0ae41f7400580c615ec11784d1044e001400b814b059a132a00bc57b045e088400b806309a20014113822b014a0bdc17782bd059a143c25d85490209005e031857b044e005c26585290985005e031857b045e1344166800580c60014090814b095100162bd822f0442001403184d10456083c05282f705de0af4018801701560b8401bc3210811005e00b813102721262018c031094a125c15c833e800b018c002812101f90016031857b045e1344113822b04420bdc17782bd000a029c01b803b023a03f60cf84a88077018c0cf8456806f0ca401b81f9041200ea053c321052900ee19082e1080d0016031857b041e017c2878321015602a401d8015000a0474254818f0336129a002c0630af608bc2688227041e114c00284508077018c2bd822f09a2089c10784af093a001609c8004802b00540fc803b06960ee41c380fc80c715ec28780a700d6018c27d854280c715ec053806300d6113c034835f046a143c01881d103a60a241d2820103e2080c14981e288b3)) (q (ReplayFast.packedGroup 6 0x724041823300f10406080817d064209dc20b82d902ba109410fc25101070bf4041410187fe096c08041f382ca07cc04681b5043d040616b80dd0202065c207425b85ae07a41838277082e0b640e481af067207ec11b842284a70bf418081b5020a07cc16c8078836f06c40f9413781a2039427640b180de095c0904083839201a416c82ff054e06dc12781f50106017410e8137016104ee034806f011a095c09d82d1024104ee03c80a101e60afc09d425183920b640a680a101e60afc117413b82760c5a09bc137002606c410680c100d1093e0bd850101590936046816484970a0c1e9424785aa08de11b8511048906be19081ae848b0b84198413d875204f209fc0890172073409f41e381ea062e0f18314831306240c5423585a608d211bc2a105c20b3a11ac2d705aa0fe2111c263012a088a119c0f302c508be0f1831283ff07fc10e806f047e07d2116c3af072e13b2115c0970025072e0fa821d0419061600781f4826f072c09b412f830a04ba113c00d001e044402f81f481e303c407480b8833707040cd4223862a0ebc1c58246837303cc0dc807884430b0c151822083f70b0c0fd422186160aea0f7c2e1084504ee0f783ae80db01b409d415d860a0572097c12f062905a60e680f900f1034e0798168816b061419940b3864202d400780b300ba07d40698004843f06c40344219865a099414d418b8126062a10bc2d505a61062108c2e500be0b9a107c275048905d607d8078820f041c1b28174840302840fec2fd00d107ee15180a083f30c4c0eb83ae83df0dac0b441eb85ba011c10641e3875e0dac0b141d982020f420ebc36b02c9074e037809c83a3017402c80e0835f05f419741ab866e13f20d2c2690781066e151819a833b060416e80470249065e0c2819682cf02340b34091850202440c5419b858a02820b8c1710521065606583af04ba0c520c9c16501fe0ed418a418f84ca01ba0c6c08f02c9062e12d82468313059407f838e82ef0d0c1e64175825611ea0b6c0cd00c1015e0b6805682e303f40684147828e0182025c07905b20b6c025415d866a0cba0adc1bf00ed0556037815385fa02820a8c1c500ed05360e48078828b0714282413f854e004a09ec3af062904de04c806882670a9c1528012825f05140cb412d84b20482091c55b062104862ad8314823b13cc1cc83b1062904660f881f50362083208bc2dd041504560d481a5065d043e11581d4821b02ec1b441058642140a081c3b30725032e1df80ca82030df41bd40ff86fa0dc207ec3a3074103961d1839a81c70e8c1c640df87460d6a05dc3c9017503761e2832481a30f0c19240cb877a0c9205dc3a705d502e618382ae815b0c840bb40ab860a0c6a053c3090499028618382ac81130c1c15a407f860e0ac203cc307056501de184825280eb0c24127406f8612092a034c30904a1019e182831c80af0c1418f4055864205d2000c0010aa5014e000844a80a3000422240498002110201ec001087d00e600084388067000421b4029800210d2013c001085500960008430803f000421e401b8002112200ac2dd024500160028321019202dc00380e30112005200bc001087500160028001086201d401a8007013e119a002c01b000a007c00b8025004e00a42634027829a155c262402580ea0bb41778327006a0d8406f80dd02e209ac067831b03be0a6a00bc01f00ea001400b832b064e06ac01a8009004a0bb417b82ef064e05bc08082c70636076415d4025803e001403a8035001203fa00fc0050242007c0008349088d007e000844300ce112a00dc0050242005c000843700ea12bc252832b0652008c01a81230042007c1b0802508c6114c19d84ab041602ec0fd83d6802f0014090832b065201e400d8023002e009a014c2cd0985009e03c813f02b5006e03c813f02ba00040d3843a802f144c0934005800a005c013856f0002015c2184017890a001600d8005093612dc01480d1099e033c00b806d0066134424d82f705de063415e84c9057202ac01b4033800210f4011848d025a143408a8057095100a62678027819e15f2002c01b0002031c097802900a2033c27d8005088612ec26f84db042a01b4029834d076e0d9c1c2802700ea039407040278aa212ea002c01b0052014406784fb007a009c0198055043204bc0638001000a10d42a2849f00ea0384146823707120ddc1aa8038800b031c00d812f0052014427d803d019e009c0198055000a086427d852b00a60d441d5838100020864067818d088206bc29b4033803600a4028803d09f6033c0138067000b01d40024027825e031c26084a309c608440368053069e0ee41ac8363004e000402b844a804f00042258075018e12d42b280e7020e044c08b846106fe009c05c803308c900f627d812f018e0654024821900d2015401e852b00a60d341db836702a901ae13684f480d3031c0978049031213ec0338023043206540638003067614bc22e80690925019e00082cd086d01260ca84fb019e000422584c109c601d4011821100da1254035815108c2044c08a837f096a036c024828880af01d4190802300ce00d2028c4dd0036015c028403d800600f202bc03d009b000c026403d86560ca4190803100ae016c0378023025200f4087406f81420052035c49500d3019408c815080ab0004190843900ea) (ReplayFast.packedGroup 6 0x5dc169812104e60faa0bbc42101460f7a085c25d04f20f72069c25d084101160df82dd0782056c11f8241008a034a07dc0650241000e0858002805700ac07d417584f209dc1ec4171837604b20a9c27502a501be079806e82db09641f4406f80fe0bf4037407782d201dc1f4416987d609ec1f440cb85ae0f8203bc3eb04460f52015c007039e01dc15f80cb060e028417e82f705e200aa03bc2bf011202e40e781328043071c0f3802100ed000e00181e4805700ac03440c1814a0302051c25f0145027604e80c482c309cc1cf407b808e07ac07a807b0189057e03e845882bb0c1c16d81aa8253060402382dd0251056616c81c90401054e0a983da82ab06b410d853c82a709d4141841481db0b541ec406580ca0f6413f841680db085403640cd808e0b74069409b85aa1052032c27d049500ee032803a808b011404d408782fa021a053c17f019900ae01580ec8013002416e81ae8117099c05340818102022c053415184c213a208ec2e1085102ae0e0811c8147023c05180ab02c9053e007800b0135053616d8078828b0bcc0a2409381260ebc277405785ba015a0a4c14f02d9051e10181b6828701f40a18554827f0aa427a413b838a054c0c7410d84ca054205ac10d016904de16c813e825b0b6405040eb839207f40754103830e040a095c30909f1047616c808882230524088410d83b2065a059c3f107da0b041f7405580aa026a012c0b30049042e11281b303a9024e04981d6820f00bc04240c985aa0f9a03dc0c900f614b2082c1a103320cba081c1770665040604a816480eb093403a40fd85b607f403c40f5808e045a078c2dd02d103ae16c814c81870b6c061405d86420172072c15902ae0182068c08f03250336094812702ae0442065c2a5037a0282002c19f0009030e15380f7017102be0788110813b032405b4087802602bc07540858362004a02ec011001a02dc28a805d00e307d40024057808e0822016c02d0139015604280870605010e14f813c8013010c0388055007e015c02a80430011015e139819480870a7c02b827305a6010a060c25d023901c602a84208013002421340598256041a02bc05707fd00260048055084200241ff829f00af03d408681628013002419a830500ae09cc060405785a206ba004c0550012015c13980590821015e02a8009046a015a02cc23501960f2c05a405784e6010e14f84f4807f0b5c16984008013002405284f30732040c12a400980120c0417a8161007e01641e0809d0016010c0e180d3065a015a01fc17d007e01c202cc17d04d2016401fc05b019a042a004c03f034a002201fc1d1027605f41278011001a090c12480ad02f6033401f40ab86d60d5a02cc07101c2153404e80c300b2002c0e181f5040d01ae1398170801305f4004824e807f07d40a3803f047a081a02ac05500d602ac19a810102ea0fac19a8101010603061dd817904a902ae06083eb00d6015406882a30616066c0ba8083015503461f580d1010601540ba80cb079605740f68245016a102a068c0c105b205540e080fd014102ae06e80ff01a20cb4055825702e1034611980b880130024006810481830b2403540b181260622035c0b1025a01540ba80c101a20eec27880e5084a01ac138412d816204dc096826300aa05d40dc8120825b057c02a8175025904de02a8175039607340f781ed026d07be02a8414839b015420f417584ea05d20dcc2d1037101ae0ae806b05960cc20dcc315075e0dac1c583a902c6083c14e81b883970b5416b83f482eb09cc13b841282bf0b5416b83f681fb0a9c15280fc82ab0b640058043039a034a082c09d027502c60e080b0817f01ec1ca40b185b201540be819b02aa034c0828043061a02c407d807905fe02fc127410582fa0bf4180824300f202bc08241558022002c1528174827705f403880cd015903ae07580ac81fb05f40758013015e093a075c15f02c2004a038c0c500e20382069c1cb04150156142805481630c1c190815f054e0c0a041c2d505ae0fea02ac1c50162020c06982d1060e05f4190832f043e026419181ef00f203ec0af80eb01d2029402a8271030603941e7833281a70b5c20240c185aa0b5c1fe40838162034c041827301ba0eec06880ff09e203f4060815d048a07b420e841b05460b0c119807e818305f416c8507041608c4147825700de01dc17e8301018204140a640b181a602c419182d1027502c6069827302fa0eec1a28375030609cc058830103e613ca09dc17d02aa0ebc1d6839709e20ccc0c184f3014a02b418082ff027507ce05280ac83df0bf415382a5045601a2069c1c501a6020c0f781f3082e07b413b826e83df0b64105810103e610940fd821103de108c11b82450796032c13684eb0182087e03b80690632054a069c1f3038a034a0f9c2d707fd034e06982d902aa0eb427881f3054609420f9c1ef0661034e06981f184ee105a069c0dd0242157405880ff04ae0afc17e807700fe02340694155862a0c4c12b82bf02a9066e16c819a82030c1c16c81ae810707a427f81f30202020c0f8822904420fec123840283ff08b4189410183e604040be840503d2057410f82d507f5020e0be830706420b640e48083065e028418c81ff00de01dc10680c104a507ce08082d703d20576139813682030ffc16b810101ba03fc0be81f305b2))) (q (q (ReplayFast.packedGroup 5 0x29c03b81a1010d006e18382db01aa008c018819d02ae04540d481a701ca015c17782f70036014c0028067044a0aec0424031808e011407c80c305b6046c018805f03ea02260e080f480630c1c01880af020a021a03cc30700f20ca4181408580060472040c13502a9015602f85788027030c00980f900a901b60e4806c8057000c015407b830a02da015c02b0625015e2a581430aea015a032c1db03ba07aa021c003008603cc117404380ca010a03ac18100f50196001807501b6019410b83e70aba0a0c1ea4077860e02e417b832e80cb01940018075810a03242ae406d829a020407e406580ca036c021406580ca054c001806d01361572036c00300da0c4c1d7836b020203b2036c06502a601da032c06504ae01b40018313075e0dac0e280030126053417e807480cb01b4001808900ca048a049c08300ca1572036c003038a063c0ba82fd029a01b2044c2d501a20f62042c27303e101be16983ec805f04a40ce81eb00ae03a401781b1020e021c113406d81061572021c261025e01b40378085008501be021800306220ebc1b583eb02c60594079808d01d6032403783e6810b000c18883af06d60594046810c8087010c1f640818132025c099407f83d6021402b402b80560eb2037c27d0ab901b6049840c80d309740b04055826e01161528170807f04c4036402b853e02ea001c02b008a000c1308055042e00fc16981930302011c210808d0182031202ac04504c200ac090818b027a0aa41398420805700ac0e28261057e064c0c5808d01e601a417e807e808b0c3c0158265004205bc0a8402b81260fa2010c081013d000e01082bf00de000c015817504ca06fc0ad855903cd0086001806f04ca00ac18782bf004202cc09d810d038a08640a7810f03c1008600182bf00de0994015802100aa01dc10b8045007d01561328309021a0a8c285814500a901de130812080df0fa41ea809502da064a001c02b0156022403b806f038a0afc0cd82d90a0e000c106406f8156022403b81c5019201ba055c10b04e603441ee408982f605dc16981208057034c06e81c1057e04b415380ab05b2022401580dd047601da06ec17501a603ec0448083038a01be15f80dd024203fc12b806f02c503ee044808302cd034e07d8089007e08ec06981770216078c13983fe81a7037407f80d3027e058a069c0d3024102260ac8089057e0b6c09d823b02ea03240b3c16d02410566044823b01f7085c0ac826101f505661ea83e7053e0a0c27a40fb8832048414183de811305e416d82bf00ee071404480f304c20c541d7836b01f6059c0ac40fb8192098407d417982f205ee12e83ea82f3) (ReplayFast.packedGroup 4 0x540a3800480170cac17b82ef000e0b6c155800b001a049408b820d027213fc10e807d03be014c024806102be0094019814100520af400f82b902e600da006c00d03be013a006c041000e01cc16d82ab05ee03c40898205001a004401a81e9004a00cc01c8051000214ac01480530426039c1148149003e05cc0638058801b0aac16d820503d2001c039800d0296008c01e8025006600e400f80010a56031c007400d85560b6c10284ff03d20104003807305ee03c40fb803505be0bbc17b82bd0642009401c80010052003415c853e802300640118052801f0b84040400d807e0142005c00b019e0132005c05b05560cac16d8125041a077c14c8016800f011c0c082db060e00340038011001e002c0dd807f01ea0a1c14b81b50642074c04e4007801a011c0c082db060e001c11c82870a3e01c2003c04705b60824006801300be035c0038055032200ba009c2db0231003600381d1011207d4003808905b6003c0058045037606d405f80e100ca016c0e98074800f011c0c08007001a03e415580f503d6087406c80d501ca01840ce810900f6031400d800f036a004a00dc00d000e0aac066401380ca074a006c047025201b40c082db060e045417c82ef05ee0bec2a0805d00f2003401680c4800f011c0c082db01860114009801b000e)) (q (ReplayFast.packedGroup 3 0xfaa007c10307c50036168812b0105001e000816901620fa2000c001000702d41f2400181b60f5413c8003000e02341b6806f001a032c00080c8801b0574065400b81460f52001c3d507e2023c00181f8800f0f540c6808f06d20dbc1b980df01c605ac048818307d2099c04580210602139c13c80bd0346029405480ad07c50016001806903fe08c40f4850680030bdc16d800103820282000c321000e07dc16d8113000a03bc00580f702360aac08f85330222045c106856703d208c40ef8001007a009401c802700a6086c00e80630075002e17d82f705de0be40e08078800b0bdc078832b000e0b6c00581270096) (q (ReplayFast.packedGroup 1 0x3c0058003001a002419a83f1005600141f6400d8006001c005804307e200041f5825f001e0c8419a800d00d500160008007000a0faa005c0010016) (ReplayFast.packedGroup 0 0x80070612)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11152 : (runProg 5 (evenMask 217) (s11152,get4 s11152 0) p11152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u12 := (R (R (R (R (R Z4765 u20 20) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u45 := (R (R (R (R (R Z5169 u20 20) u56 56) u84 84) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u47 := (R u63 (R u45 (R u43 Z2413 43) 45) 63)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s11152 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1954,(R (R Z5300 u56 56) u120 120),(R u1 Z7 1)⟩,⟨(R u65 Z415 65),(R u62 Z2367 62),Z6272,(R u65 Z415 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u121 Z2963 121),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u126 Z1546 126),Z3645,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z2012 71),(R (R Z5840 u56 56) u120 120),(R u65 Z63 65)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u57 (R u53 Z2518 53) 57),(R Z6440 u47 47),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1114,(R u126 (R u121 Z3157 121) 126),Z1114,Z1114⟩,⟨(R u80 Z1642 80),Z3762,(R u80 Z1642 80),(R u80 Z1642 80)⟩⟩,⟨⟨Z289,(R u121 Z2119 121),Z6004,Z289⟩,⟨Z683,Z2668,Z6532,Z683⟩,⟨(R u71 Z1163 71),Z3326,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z1750 100),Z3876,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u43 (R u12 Z2252 12) 43),Z6100,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u80 (R Z809 u76 76) 80),(R u63 (R u53 Z2836 53) 63),(R Z6680 u47 47),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u121 Z1280 121),Z3505,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z1865 100),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1974 u110 110),(R (R Z5578 u56 56) u120 120),(R u65 Z22 65)⟩,⟨(R u65 Z424 65),(R (R Z2451 u109 109) u127 127),Z6352,(R u65 Z424 65)⟩,⟨Z1051,(R u126 (R u121 Z2997 121) 126),Z1051,Z1051⟩,⟨(R u63 Z1569 63),Z3696,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z2019 71),(R (R Z5866 u56 56) u120 120),(R u65 Z67 65)⟩,⟨(R u45 Z609 45),Z2564,Z6460,(R u45 Z609 45)⟩,⟨Z1128,(R u126 Z3197 126),Z1128,Z1128⟩,⟨(R u80 Z1652 80),Z3835,(R u80 Z1652 80),(R u80 Z1652 80)⟩⟩,⟨⟨(R Z294 u69 69),Z2171,Z6024,(R Z294 u69 69)⟩,⟨(R u80 (R u71 Z733 71) 80),(R u100 Z2706 100),Z6576,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u71 Z1171 71),Z3372,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1755,Z3881,Z1755,Z1755⟩⟩,⟨⟨(R u7 Z340 7),(R u100 Z2282 100),(R Z6188 u11 11),(R u7 Z340 7)⟩,⟨(R u65 Z843 65),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7253 u11 11) u28 28),(R u65 Z843 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3563,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z1871,(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1981 7),(R (R Z5640 u56 56) u120 120),(R u65 Z33 65)⟩,⟨(R u12 Z453 12),(R (R (R Z2477 u16 16) u47 47) u64 64),Z6380,(R u12 Z453 12)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R Z1604 u91 91) u127 127),Z3716,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩⟩,⟨⟨Z141,Z2030,Z5968,Z141⟩,⟨(R (R Z647 u69 69) u109 109),Z2610,Z6476,(R (R Z647 u69 69) u109 109)⟩,⟨(R u7 Z1139 7),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u65 Z1692 65),Z3860,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u7 Z315 7),(R Z2187 u110 110),Z6052,(R u7 Z315 7)⟩,⟨(R u71 Z742 71),Z2772,Z6600,(R u71 Z742 71)⟩,⟨(R Z1203 u20 20),Z3385,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1765,Z3886,Z1765,Z1765⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R u45 (R Z2318 u41 41) 45) u47 47) u61 61),(R (R Z6224 u11 11) u47 47),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u65 Z856 65),(R u121 Z2955 121),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3570,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1993 7),(R (R Z5740 u56 56) u120 120),(R u1 Z39 1)⟩,⟨Z484,(R u80 Z2500 80),Z6408,Z484⟩,⟨Z1088,Z3114,Z1088,Z1088⟩,⟨(R u80 Z1635 80),Z3737,(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩,⟨⟨(R Z268 u5 5),Z2058,Z5988,(R Z268 u5 5)⟩,⟨Z652,Z2632,Z6508,Z652⟩,⟨(R u7 Z1148 7),(R (R Z3315 u120 120) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1712,Z3868,Z1712,Z1712⟩⟩,⟨⟨(R u71 Z322 71),(R u43 Z2245 43),Z6076,(R u71 Z322 71)⟩,⟨(R u80 Z798 80),(R u126 Z2815 126),Z6652,(R u80 Z798 80)⟩,⟨Z1222,Z3443,Z1222,Z1222⟩,⟨(R u100 Z1853 100),(R (R Z5009 u56 56) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R u62 (R u45 Z2358 45) 62),Z6252,(R u80 (R u71 Z368 71) 80)⟩,⟨Z909,(R u121 Z2959 121),Z909,Z909⟩,⟨Z1497,Z3616,Z1497,Z1497⟩,⟨Z1928,Z5262,Z1928,Z1928⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1957,(R (R Z5304 u56 56) u120 120),(R u1 Z17 1)⟩,⟨(R u65 Z418 65),(R u62 Z2368 62),Z6276,(R u65 Z418 65)⟩,⟨Z1023,(R u121 Z2964 121),Z1023,Z1023⟩,⟨Z1553,Z3649,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z2013 71),(R (R Z5844 u56 56) u120 120),(R u65 Z64 65)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u16 16) u28 28),(R u121 Z2535 121),Z6448,(R (R (R u12 (R Z569 u11 11) 12) u16 16) u28 28)⟩,⟨Z1124,(R u62 Z3191 62),Z1124,Z1124⟩,⟨(R u80 Z1644 80),Z3763,(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩,⟨⟨Z291,(R (R Z2131 u107 107) u109 109),Z6008,Z291⟩,⟨(R u80 Z689 80),Z2694,(R Z6548 u28 28),(R u80 Z689 80)⟩,⟨(R u71 Z1165 71),Z3333,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z1751 100),Z3878,(R u100 Z1751 100),(R u100 Z1751 100)⟩⟩,⟨⟨(R u7 Z335 7),Z2254,Z6124,(R u7 Z335 7)⟩,⟨(R u80 (R Z810 u76 76) 80),(R u63 (R u53 Z2839 53) 63),Z6688,(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3519,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u100 Z1866 100),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1975 u110 110),Z5603,(R u65 Z23 65)⟩,⟨(R u65 Z428 65),(R (R (R Z2453 u107 107) u109 109) u127 127),Z6356,(R u65 Z428 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u121 Z3046 121),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z1601 u91 91) u127 127),Z3708,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z2021 71),Z5956,(R u65 Z69 65)⟩,⟨(R u45 Z615 45),Z2602,Z6464,(R u45 Z615 45)⟩,⟨(R u7 Z1132 7),(R u126 Z3199 126),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1654,Z3854,Z1654,Z1654⟩⟩,⟨⟨(R Z298 u69 69),(R Z2183 u110 110),Z6028,(R Z298 u69 69)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u53 Z2731 53),Z6580,(R u80 (R u71 Z736 71) 80)⟩,⟨(R u71 Z1172 71),Z3373,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1756,Z3882,Z1756,Z1756⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z2285 100),(R Z6200 u11 11),(R u7 Z341 7)⟩,⟨(R u65 Z845 65),(R (R (R (R u57 (R (R Z2948 u25 25) u41 41) 57) u58 58) u59 59) u61 61),(R Z7396 u47 47),(R u65 Z845 65)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),Z3564,(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59)⟩,⟨(R u45 Z1876 45),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R u45 Z1876 45),(R u45 Z1876 45)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u7 Z1984 7),Z5710,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u26 (R u12 Z456 12) 26),(R u80 Z2487 80),Z6384,(R u26 (R u12 Z456 12) 26)⟩,⟨Z1076,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z1076,Z1076⟩,⟨(R (R Z1605 u91 91) u127 127),Z3719,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z2052 u36 36),Z5976,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R Z649 u69 69) u109 109),Z2611,(R Z6484 u47 47),(R (R Z649 u69 69) u109 109)⟩,⟨(R u7 Z1143 7),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u65 Z1698 65),Z3861,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z2188 u110 110),Z6056,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z745 71),(R u62 (R u53 Z2777 53) 62),Z6608,(R u71 Z745 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z3388,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z4914 u20 20) u84 84),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩⟩,⟨⟨(R u71 Z363 71),(R u62 (R u45 Z2351 45) 62),(R Z6232 u11 11),(R u71 Z363 71)⟩,⟨Z864,(R u121 Z2956 121),Z864,Z864⟩,⟨Z1461,Z3572,Z1461,Z1461⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5224,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u7 Z1996 7),(R (R Z5744 u56 56) u120 120),(R u1 Z41 1)⟩,⟨(R (R Z487 u76 76) u90 90),(R Z2501 u110 110),Z6416,(R (R Z487 u76 76) u90 90)⟩,⟨Z1103,Z3118,Z1103,Z1103⟩,⟨Z1637,Z3739,Z1637,Z1637⟩⟩,⟨⟨(R Z269 u5 5),(R u100 Z2067 100),(R Z5992 u28 28),(R Z269 u5 5)⟩,⟨Z657,Z2660,Z6512,Z657⟩,⟨(R u7 Z1149 7),Z3318,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1744,Z3873,Z1744,Z1744⟩⟩,⟨⟨(R u71 Z330 71),(R u43 (R u12 Z2246 12) 43),Z6080,(R u71 Z330 71)⟩,⟨(R u80 Z800 80),(R u126 Z2816 126),Z6656,(R u80 Z800 80)⟩,⟨(R (R Z1231 u84 84) u120 120),Z3456,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u100 Z1858 100),(R (R Z5018 u56 56) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R u62 Z2360 62),Z6260,(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2960 121),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1498,Z3619,Z1498,Z1498⟩,⟨Z1931,(R (R Z5265 u56 56) u120 120),Z1931,Z1931⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1971 u110 110),(R (R Z5310 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z421 65),(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6284 u47 47),(R u65 Z421 65)⟩,⟨(R u53 Z1032 53),(R u126 (R u121 Z2992 121) 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3689,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z2016 71),(R (R Z5850 u56 56) u120 120),(R u65 Z65 65)⟩,⟨Z599,(R u121 Z2541 121),Z6452,Z599⟩,⟨Z1126,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z1126,Z1126⟩,⟨(R u80 Z1646 80),Z3803,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨Z292,(R (R Z2157 u41 41) u58 58),Z6012,Z292⟩,⟨(R Z703 u110 110),(R u100 Z2695 100),(R (R Z6560 u28 28) u47 47),(R Z703 u110 110)⟩,⟨(R u71 Z1167 71),Z3341,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z1752 100),Z3879,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u7 Z337 7),(R u100 Z2279 100),Z6168,(R u7 Z337 7)⟩,⟨Z811,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6708 u47 47),Z811⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3524,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u100 Z1867 100),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1976 u110 110),(R (R Z5614 u56 56) u120 120),(R u65 Z31 65)⟩,⟨Z440,Z2454,Z6368,Z440⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z1602 u91 91) u127 127),Z3713,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z2022 71),Z5960,(R u65 Z70 65)⟩,⟨(R Z620 u5 5),Z2607,Z6468,(R Z620 u5 5)⟩,⟨(R u7 Z1135 7),(R u126 Z3201 126),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u1 Z1663 1),Z3858,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u7 Z304 7),(R Z2185 u110 110),Z6040,(R u7 Z304 7)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u53 Z2735 53),Z6584,(R u80 (R u71 Z739 71) 80)⟩,⟨(R u71 Z1174 71),Z3382,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1757,Z3883,Z1757,Z1757⟩⟩,⟨⟨(R u7 Z344 7),(R u45 Z2304 45),(R Z6208 u11 11),(R u7 Z344 7)⟩,⟨(R u65 Z847 65),(R u121 Z2950 121),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z3566,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1987 7),(R (R Z5714 u56 56) u120 120),(R u1 Z36 1)⟩,⟨(R u26 Z459 26),(R u80 Z2489 80),Z6400,(R u26 Z459 26)⟩,⟨Z1077,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z1077,Z1077⟩,⟨Z1606,Z3733,Z1606,Z1606⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z2053 u36 36) u56 56),Z5980,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z650 u69 69) u109 109),Z2612,Z6492,(R (R Z650 u69 69) u109 109)⟩,⟨(R u7 Z1145 7),(R u126 Z3303 126),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u65 Z1703 65),Z3864,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u43 (R (R Z2212 u11 11) u41 41) 43) u47 47) u59 59),Z6060,(R u71 Z320 71)⟩,⟨(R u80 Z787 80),(R u62 (R u53 Z2780 53) 62),Z6632,(R u80 Z787 80)⟩,⟨(R (R Z1207 u20 20) u56 56),Z3390,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R u62 (R u45 Z2354 45) 62),Z6244,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u26 Z882 26),(R u121 Z2957 121),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1495,Z3575,Z1495,Z1495⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5258,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z2007 71),(R (R Z5750 u56 56) u120 120),(R u1 Z42 1)⟩,⟨(R (R Z490 u76 76) u90 90),Z2507,Z6428,(R (R Z490 u76 76) u90 90)⟩,⟨Z1105,Z3119,Z1105,Z1105⟩,⟨(R u80 Z1638 80),Z3756,(R u80 Z1638 80),(R u80 Z1638 80)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z2069 100),Z5996,(R Z270 u5 5)⟩,⟨(R (R Z675 u16 16) u30 30),Z2665,Z6516,(R (R Z675 u16 16) u30 30)⟩,⟨(R u71 Z1158 71),Z3319,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1746,Z3874,Z1746,Z1746⟩⟩,⟨⟨(R u71 Z331 71),(R u43 Z2248 43),Z6084,(R u71 Z331 71)⟩,⟨(R u80 (R Z805 u76 76) 80),(R u126 Z2818 126),(R Z6664 u47 47),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1233 u84 84) u120 120),Z3498,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u100 Z1861 100),(R (R Z5039 u56 56) u120 120),(R u100 Z1861 100),(R u100 Z1861 100)⟩⟩,⟨⟨(R u71 Z370 71),(R u62 Z2362 62),Z6264,(R u71 Z370 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R u121 Z2961 121),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u126 Z1536 126),Z3620,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z1937,Z5266,Z1937,Z1937⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1972 u110 110),Z5537,(R u65 Z21 65)⟩,⟨(R u65 Z422 65),(R (R (R Z2450 u107 107) u109 109) u127 127),Z6292,(R u65 Z422 65)⟩,⟨(R Z1044 u5 5),(R u126 (R u121 Z2996 121) 126),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3690,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z2018 71),(R (R Z5860 u56 56) u120 120),(R u65 Z66 65)⟩,⟨(R u45 Z606 45),(R u121 Z2542 121),(R Z6456 u28 28),(R u45 Z606 45)⟩,⟨Z1127,(R u126 Z3195 126),Z1127,Z1127⟩,⟨(R u80 Z1649 80),Z3833,(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩,⟨⟨Z293,(R (R Z2159 u41 41) u58 58),(R Z6020 u47 47),Z293⟩,⟨(R u7 Z719 7),(R u100 Z2700 100),(R Z6568 u28 28),(R u7 Z719 7)⟩,⟨(R u71 Z1169 71),Z3351,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z1753 100),Z3880,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R u7 Z338 7),Z2280,(R Z6172 u11 11),(R u7 Z338 7)⟩,⟨(R u1 Z823 1),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7043 u11 11) u28 28),(R u1 Z823 1)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3545,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u100 Z1870 100),(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1977,(R (R Z5635 u56 56) u120 120),(R u65 Z32 65)⟩,⟨(R u26 (R u12 Z452 12) 26),(R (R Z2475 u47 47) u64 64),Z6376,(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R Z1074 u69 69) u117 117),Z3071,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1603 u127 127),Z3715,(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z2023 71),(R Z5964 u11 11),(R u65 Z71 65)⟩,⟨Z631,Z2608,Z6472,Z631⟩,⟨(R u7 Z1137 7),(R u126 (R Z3210 u110 110) 126),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u1 Z1672 1),Z3859,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 Z314 7),Z2186,Z6048,(R u7 Z314 7)⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R u53 Z2740 53) u61 61),(R Z6592 u47 47),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u71 Z1175 71),Z3384,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1758,Z3885,Z1758,Z1758⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R u45 (R Z2316 u41 41) 45) u47 47) u61 61),(R Z6212 u11 11),(R u71 Z361 71)⟩,⟨(R u65 Z849 65),(R u121 Z2954 121),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z3569,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1990 7),(R (R Z5735 u56 56) u120 120),(R u1 Z38 1)⟩,⟨Z473,(R u80 Z2498 80),Z6404,Z473⟩,⟨Z1079,(R (R (R Z3097 u28 28) u58 58) u64 64),Z1079,Z1079⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3735,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z247,(R (R Z2055 u36 36) u56 56),Z5984,Z247⟩,⟨(R (R Z651 u69 69) u109 109),Z2613,Z6500,(R (R Z651 u69 69) u109 109)⟩,⟨(R u7 Z1146 7),(R u126 Z3306 126),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u65 Z1704 65),Z3866,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 Z321 71),Z2242,Z6068,(R u71 Z321 71)⟩,⟨(R u80 Z788 80),(R u62 (R u53 Z2781 53) 62),Z6636,(R u80 Z788 80)⟩,⟨Z1210,Z3433,Z1210,Z1210⟩,⟨(R u100 Z1848 100),Z4926,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨(R u71 Z366 71),(R u62 (R u45 Z2356 45) 62),Z6248,(R u71 Z366 71)⟩,⟨Z897,(R u121 Z2958 121),Z897,Z897⟩,⟨Z1496,Z3613,Z1496,Z1496⟩,⟨Z1924,Z5261,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z2010 71),(R (R Z5771 u56 56) u120 120),(R u65 Z62 65)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u57 (R u53 Z2512 53) 57),Z6432,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1108,Z3120,Z1108,Z1108⟩,⟨(R u80 Z1640 80),Z3760,(R u80 Z1640 80),(R u80 Z1640 80)⟩⟩,⟨⟨Z288,(R u121 Z2117 121),Z6000,Z288⟩,⟨(R u80 Z680 80),Z2666,(R Z6524 u47 47),(R u80 Z680 80)⟩,⟨(R u71 Z1161 71),Z3322,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z1749 100),Z3875,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u71 Z332 71),(R u43 (R u12 Z2249 12) 43),(R Z6092 u47 47),(R u71 Z332 71)⟩,⟨(R u80 (R Z807 u76 76) 80),Z2825,Z6672,(R u80 (R Z807 u76 76) 80)⟩,⟨(R u121 Z1279 121),Z3501,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z1863 100),(R (R Z5044 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩⟩,⟨⟨(R u1 Z392 1),(R u62 Z2364 62),Z6268,(R u1 Z392 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u121 Z2962 121),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u126 Z1541 126),Z3642,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z1951,(R (R Z5295 u56 56) u120 120),Z1951,Z1951⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11152 ok11152)
