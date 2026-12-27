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
private def s33940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 936849888569327652) (lf 90117)) (node (lf 15235080355) (lf 16644137080) (lf 15235080355) (lf 15235080355)) (node (lf 15637995717) (lf 8412724198492798189612) (lf 15637995717) (lf 15637995717)) (node (lf 66527500738601) (lf 1103490771766001706) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1138699) (lf 9060122648) (lf 8781695136252470034526) (lf 1138699)) (node (lf 59926672416805) (lf 1117009263874179096) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 12885426230) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 7969687068957837836296) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 1105960) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944592) (lf 918820091930968092) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973270551) (lf 1008918473160212556) (lf 5973270551) (lf 5973270551)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 102260621656075) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 13690830888) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909264) (lf 675614719150833672) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391797) (lf 6051225692985136201750) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3342697) (lf 891813892429758502) (lf 1204359)) (node (lf 125355869642914) (lf 7113867288) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077577) (lf 7113982004) (lf 15638077577) (lf 15638077577)) (node (lf 7315742797) (lf 118759604838488) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 123154362794008) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 15435874328) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 7114276918) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185273) (lf 828759097586614280) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 11543085067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 123155772080156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1117004865827848268) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 8191264172823892541452) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 112159515033676) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 125351439925288) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 1103472078054785036) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309887) (lf 8560036930209727168534) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1044936280029069354) (lf 2483134469)) (node (lf 1035923583015338118) (lf 123151745187864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 1117004865827602484) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007735) (lf 1103509466550960216) (lf 1007735) (lf 1007735))) (node (node (lf 647215) (lf 837755296490422283) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 6862963500321660567580) (lf 4228243499) (lf 4228243499)) (node (lf 696403) (lf 16643981366) (lf 696403) (lf 696403)) (node (lf 2105533) (lf 8560226073697495678984) (lf 2105533) (lf 2105533))) (node (node (lf 117108525670533) (lf 125353386082356) (lf 117108525670533) (lf 117108525670533)) (node (lf 105016045559979) (lf 1116987273641295912) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869909) (lf 1026943867054456922) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 6493992585651732906004) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 14228217940) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 1116987273641361452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1103473178237517846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 8560172038198548529174) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 3539325) (lf 1044943977549987910) (lf 73735)) (node (lf 58827831877675) (lf 918839882200645656) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 1117015860944044084) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023635) (lf 6051207670890045292552) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941189365801) (lf 85769020932124) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632900) (lf 918839883140268096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105569) (lf 8559955859918876213260) (lf 2105569) (lf 2105569))) (node (node (lf 10604437638) (lf 6040240139) (lf 10604437638) (lf 10604437638)) (node (lf 1564735) (lf 442408) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 9150612004428334268512) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 882806691967041556) (lf 3408169) (lf 3408169))) (node (node (lf 1008911880251736208) (lf 15033524320) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15369609413) (lf 918828888023990316) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526567) (lf 1103512761596231716) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 8191210137324945391642) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1071957877390688292) (lf 155659)) (node (lf 1351717) (lf 954848888546885656) (lf 1351717) (lf 1351717)) (node (lf 14027382921) (lf 9150593961442522431532) (lf 14027382921) (lf 14027382921)) (node (lf 136904835916005) (lf 1103490772168654896) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 614411) (lf 102263641554968) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 737304) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 13690830902) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 7305649318299359805448) (lf 2040055) (lf 2040055))) (node (node (lf 3422724115) (lf 94567060111404) (lf 3422724115) (lf 3422724115)) (node (lf 3557187603) (lf 9150503880653881835548) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856315781142) (lf 1117004865827717196) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3260681) (lf 8560054939110678544396) (lf 3260681) (lf 3260681))) (node (node (lf 837756402579759242) (lf 102263910383674) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691389105) (lf 116555346772008) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 134702523547656) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 8191048005539336503318) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3457387) (lf 999900283486847014) (lf 1335435)) (node (lf 125355869642884) (lf 94561624227864) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044949476048404616) (lf 12482723892) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315497005) (lf 1103509464806129726) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 9060565016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 774704900767809564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292496) (lf 1035951066443415606) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445854497302812229816) (lf 891813890416492552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004465171) (lf 9060139060) (lf 29139004465171) (lf 29139004465171)) (node (lf 1573049) (lf 126454307012636) (lf 1573049) (lf 1573049)) (node (lf 16711885013) (lf 14227816532) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 6051207677487115059220) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 1117004867103031372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 868392) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 134702523580428) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 8560081966206000955414) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 1044936280431722544) (lf 4630814725)) (node (lf 26940786663461) (lf 426008) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1035944469373550644) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 5460866824533992112136) (lf 1007715) (lf 1007715))) (node (node (lf 1302673) (lf 954848888546885643) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 8412490002516081475612) (lf 7449600047) (lf 7449600047)) (node (lf 680003) (lf 954865381624414266) (lf 680003) (lf 680003)) (node (lf 140753864851644) (lf 6051198665889813790732) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 116558232961156) (lf 425995) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221098) (lf 112155286732840) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321741) (lf 1117015860944044122) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 8191093040436098662420) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 123154631229530) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 1026915279751790636) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616103) (lf 1103509462121775126) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 6272631660065350516762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 9060122635) (lf 1044946176573243466) (lf 1122439)) (node (lf 102815948431523) (lf 112156226453528) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 15435874356) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 828744803935240200) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 9060139048) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 918820090991263772) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530437) (lf 1008911876090445888) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248821441) (lf 7453160222693544607756) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945329673) (lf 125353386082358) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576148527) (lf 12482723880) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600517712) (lf 15033253984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 972878684514615316) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 15301640203) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 112161729380396) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 134702523793446) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 7674593222366639472676) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 828755801064947750) (lf 548883)) (node (lf 55528357437477) (lf 85769020735512) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335813) (lf 11543593004) (lf 14564335813) (lf 14564335813)) (node (lf 136355080093924) (lf 1103503966308384816) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1663115) (lf 116553869885447) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 123152416636952) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1026937269984591926) (lf 7449862223) (lf 7449862223)) (node (lf 66528440295513) (lf 6494001586253917896712) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 954857688062918700) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 954848890023739420) (lf 102266595197074) (lf 102266595197074)) (node (lf 8120901717) (lf 123158993305676) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 882806691430170636) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 12886007872) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 126450683035688) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 1103496267042521096) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 6493992586751244533782) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3309935) (lf 8560181054193896308774) (lf 1597603)) (node (lf 56628003282983) (lf 1026915279751708696) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 1026926274868150324) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 1103492972668338246) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046286980775231620) (lf 1138712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 954848888546983964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 125351439925302) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007707) (lf 999900281473581064) (lf 1007707) (lf 1007707))) (node (node (lf 29138736029701) (lf 102263909990452) (lf 29138736029701) (lf 29138736029701)) (node (lf 16644571321) (lf 837764092583575592) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 9150593983432754987092) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 828744804740546580) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1008922873824018516) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 837764092583641132) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 1103509461450686476) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3547567) (lf 909828289865531414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 891817192172601406) (lf 13221568645)) (node (lf 57727649128487) (lf 123151745204248) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 123151745499188) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 6124985639985762959368) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 85771235835932) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 9150359765465805717532) (lf 16040468655) (lf 16040468655)) (node (lf 116562394103954) (lf 1035930175722438714) (lf 116562394103954) (lf 116562394103954)) (node (lf 16577847487) (lf 828743704692031500) (lf 16577847487) (lf 16577847487))) (node (node (lf 30238650343447) (lf 102263641554998) (lf 30238650343447) (lf 30238650343447)) (node (lf 855786745484361882) (lf 136347495333928) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 1117018059967332442) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 7969741118750436147220) (lf 3522845) (lf 3522845))) (node (node (lf 15101075615) (lf 9329000538) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565910645915652) (lf 1116987273641377836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798886) (lf 1103478676735262756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 828753601236353050) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 1138695) (lf 1044953873154637912) (lf 1122313)) (node (lf 837765199746654346) (lf 112157300195352) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 918836583665713206) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 7969669054559328321544) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 116557292929064) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 10469425180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098997070630109332) (lf 125357211287616) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227907) (lf 828747003226963980) (lf 3227907) (lf 3227907))) (node (node (lf 1261056275853246472) (lf 442379) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11732412989545260630046) (lf 1026926274868150312) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401323098192) (lf 15301689444) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440941) (lf 7969849205141493235732) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 15436177510) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 954857686116761644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8781695141208057757862) (lf 1103490771497566246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277145) (lf 7969759141945038684196) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 7969786164642314584102) (lf 1138821)) (node (lf 55528894275589) (lf 3489988632) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564237449) (lf 116553870131252) (lf 14564237449) (lf 14564237449)) (node (lf 109412288176133265261609002) (lf 134703463465030) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000833945388945089052676) (lf 6039994375) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 125351439925272) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1117009263874179126) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988130267224) (lf 7969741112153366380552) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013723795) (lf 1008900883591462956) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 1026906483659063324) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901657) (lf 125358016593996) (lf 8120901657) (lf 8120901657)) (node (lf 3326221) (lf 7453367388276404027404) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873654419468) (lf 954875276826345483) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953526449) (lf 1026943867054456872) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 1103512759717183496) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 828759099868315690) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 3624304664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 112156226453556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493358686254) (lf 1103512763877933126) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385035) (lf 85765396856843) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 10469310492) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 15435874358) (lf 123709085556881) (lf 123709085556881)) (node (lf 893021) (lf 7674737322161552801800) (lf 893021) (lf 893021))) (node (node (lf 46732801122309) (lf 6040223755) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 1008900880973791272) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 126458065109076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 7969669061156398088212) (lf 3490073) (lf 3490073))) (node (node (lf 1302683) (lf 1035944471588290644) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 94564040212524) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 134702523645972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260741) (lf 1044936278686892054) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 936856486981271620) (lf 11074183301)) (node (lf 57727112224777) (lf 1008908577555300376) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 737332) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007267) (lf 7010429355525432049672) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 1035913685531148316) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 85767947190300) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076869) (lf 1026922976736215098) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753998954686) (lf 7453151215494289850380) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 84022336846697872777953286) (lf 116557292929078) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 123151745204264) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 136347495776346) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 828759098391920660) (lf 3227943) (lf 3227943))) (node (node (lf 15101075601) (lf 123154362876000) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289283) (lf 8412580083304722071596) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 1103490771363348516) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 7453250302382673575962) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740061023700435124228) (lf 9060024344) (lf 8191291226307494019142) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 1026937269984591896) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 102261695397942) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 828747002958528520) (lf 2007253) (lf 2007253))) (node (node (lf 1187977) (lf 125353386082344) (lf 1187977) (lf 1187977)) (node (lf 864788446912544912) (lf 8486340029205837201436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973368903) (lf 8265096220299510841420) (lf 5973368903) (lf 5973368903)) (node (lf 3326211) (lf 7453223273088327909388) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 918836583665713163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 112156226453544) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 136354877866086) (lf 17248821471) (lf 17248821471)) (node (lf 3244337) (lf 7674755343157132083220) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 136348502524010) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 1035922479141044268) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1103503965637296166) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 7969786163542802956324) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 972878685588357156) (lf 155653)) (node (lf 12013887651) (lf 774704900767711256) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 8486511174787770613804) (lf 13356277897) (lf 13356277897)) (node (lf 1621361843598311524) (lf 1103509463463952426) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 106507) (lf 9328558104) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 123151745499160) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 112156226453558) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 6125057697579801018376) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 327691) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8412634117704157593628) (lf 1466419) (lf 1466419)) (node (lf 6376022087) (lf 1026932871938129996) (lf 6376022087) (lf 6376022087)) (node (lf 3178761) (lf 7305676342096147333132) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 102263910252602) (lf 102815008776339) (lf 102815008776339)) (node (lf 21475369022) (lf 1117004865827602472) (lf 21475369022) (lf 21475369022)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 6125012669280108625942) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3359083) (lf 909828290939273254) (lf 1335431)) (node (lf 1026915284114751620) (lf 327704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143113) (lf 442420) (lf 15638143113) (lf 15638143113)) (node (lf 7315742765) (lf 134705745166440) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 125353386082328) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 868376) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 737334) (lf 16040714439) (lf 16040714439)) (node (lf 136904835801273) (lf 7305703361494888349704) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 11543863340) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 1026906484061798428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987481624) (lf 136353133035596) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293455) (lf 8560199054298754662412) (lf 3293455) (lf 3293455))) (node (node (lf 10537312397) (lf 13690830859) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 15301640232) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520101) (lf 1103473177566429196) (lf 59930162520101) (lf 59930162520101)) (node (lf 3350935) (lf 7969759134248457289750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 909828291610361904) (lf 4630618117)) (node (lf 126455045701766) (lf 125351036878872) (lf 126455045701766) (lf 126455045701766)) (node (lf 113263389532298) (lf 116554273030196) (lf 113263389532298) (lf 113263389532298)) (node (lf 974947) (lf 1103512765085892696) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 837755301926486044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 7527046286976412385308) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 918836584605384762) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 8191327221019652587528) (lf 2007277) (lf 2007277))) (node (node (lf 85771907383428) (lf 126452897726516) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276715) (lf 3624304680) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 1035951066443415642) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 828752501322055700) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 1117009264881107028) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 918828887084285996) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 134702523662358) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 7969903249436533407766) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3383707) (lf 1071965575314260038) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1035933474257109016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 125351439925300) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 6124994647185017716744) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 94567328481320) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 10469408796) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 8265060184905422045248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105537) (lf 8781316788803793485836) (lf 2105537) (lf 2105537))) (node (node (lf 13745439023113) (lf 9328869430) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 136347495350312) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1035951066711900256) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 891813891221798932) (lf 3522857) (lf 3522857))) (node (node (lf 123158188507280) (lf 1117015860944044039) (lf 123158188507280) (lf 123158188507280)) (node (lf 13758931077) (lf 8265060173910305767468) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 1103475378334548006) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 6494001601647080685604) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 7969849213937586257956) (lf 286731)) (node (lf 29140078338083) (lf 1008892084880637976) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638143175) (lf 1026915280154820652) (lf 15638143175) (lf 15638143175)) (node (lf 15638257893) (lf 1103492971191943216) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 102258473893899) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 136347495645208) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1117004865827602486) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7674584199774221926408) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 94567328546860) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 954848888949997596) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557378146326) (lf 8412724216084984234060) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3293449) (lf 828759097855049740) (lf 3293449) (lf 3293449))) (node (node (lf 837755303000948874) (lf 12483387450) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953575609) (lf 14227767336) (lf 12953575609) (lf 12953575609)) (node (lf 6913024067) (lf 1103489669972656136) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 8559982887014198624278) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3162479) (lf 1044936279760633894) (lf 1597579)) (node (lf 1368103) (lf 954857684640038936) (lf 1368103) (lf 1368103)) (node (lf 1044953874094915720) (lf 918839882200645684) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676941) (lf 1103500669115629636) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 9329000472) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 85765396955164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513254010252525584) (lf 123152416636982) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 9187586568371679461560) (lf 909828288926007304) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801122323) (lf 3624304651) (lf 46732801122323) (lf 46732801122323)) (node (lf 16644571321) (lf 10469851164) (lf 16644571321) (lf 16644571321)) (node (lf 16711950553) (lf 1117009263874228308) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 6124994653782087483412) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 116557292978260) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 136347495776296) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304280644) (lf 1103490769752735756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 855785094336987158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 1071957878195994672) (lf 9463472261)) (node (lf 22542605918217) (lf 136347495333912) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 116555346772020) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 7453115184498247565320) (lf 1007699) (lf 1007699))) (node (node (lf 1433745) (lf 954848892238331932) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 8486276978811053899804) (lf 11879702699) (lf 11879702699)) (node (lf 679955) (lf 8265096210403906191418) (lf 679955) (lf 679955)) (node (lf 17249001663) (lf 6124985642184786214924) (lf 17249001663) (lf 17249001663))) (node (node (lf 954848892909928580) (lf 1138740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221082) (lf 6040223784) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321693) (lf 1035953265466703962) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 8560027921910960783380) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 125353386082394) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1035922479140749356) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 765696606900404250) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 6493992588950267789338) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 9060139019) (lf 972891881070067792) (lf 1237127)) (node (lf 102816082649251) (lf 1008918473160097816) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 868404) (lf 130305886871693) (lf 130305886871693)) (node (lf 1108019663920054450) (lf 7010438362724686807048) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473609) (lf 3624206347) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 954848888547098652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 105560230543424) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 6051225687487578062860) (lf 3162371) (lf 3162371))) (node (node (lf 1261021641035644936) (lf 126452897726518) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 96111964126363120197550110) (lf 1116994970222805032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348696) (lf 1117015860944126048) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 999900282278887444) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 15301959780) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 9150503889449974857772) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 101166210834470) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 7969741127546529169444) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 828759099599880230) (lf 548899)) (node (lf 55528894308389) (lf 10469212184) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077637) (lf 1116987273641803820) (lf 15638077637) (lf 15638077637)) (node (lf 59930565173323) (lf 1103509463866605616) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1155085) (lf 116557292929048) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 15033171992) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 1035944469373550646) (lf 14027448523) (lf 14027448523)) (node (lf 13872496543863466164312) (lf 828753600028393480) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 954857684640038923) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 116558702215196) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385241) (lf 9150593979034708475980) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 909828289194442764) (lf 3244301) (lf 3244301))) (node (node (lf 1279072873654468628) (lf 12885426187) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17248559295) (lf 7114276904) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 1103500665089097736) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 828752501456273430) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 94565113888792) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 1035933474257109044) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1103500669249847366) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 136348502523928) (lf 139275) (lf 139275)) (node (lf 8707709976289488437388) (lf 1008892084880736284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206735) (lf 15301640246) (lf 15101206735) (lf 15101206735)) (node (lf 1007675) (lf 1044936277747367944) (lf 1007675) (lf 1007675))) (node (node (lf 46730922074117) (lf 116557292929076) (lf 46730922074117) (lf 46730922074117)) (node (lf 16644571321) (lf 864785690750451752) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1026937270387376212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7010438369321756573716) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 1008922874092453972) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 864785690750517292) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 1103472078591655956) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178821) (lf 936849887629803542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 972881985465417790) (lf 10000375941)) (node (lf 57727112241161) (lf 442392) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 125351037190196) (lf 59928551710733) (lf 59928551710733)) (node (lf 679987) (lf 6272559592575707807752) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 1008892084880637963) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 85765531271196) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 102261695660090) (lf 1744981) (lf 1744981)) (node (lf 16040845503) (lf 7010429357724455305228) (lf 16040845503) (lf 16040845503))) (node (node (lf 2080579607) (lf 102263909990454) (lf 2080579607) (lf 2080579607)) (node (lf 12953559227) (lf 102258474139688) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 15435874394) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 8560036929110215540756) (lf 3227941) (lf 3227941))) (node (node (lf 12953297041) (lf 1138778) (lf 12953297041) (lf 12953297041)) (node (lf 11953940565911115702276) (lf 8412553061706957799468) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 108203214755541699262988326) (lf 792723702625468452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490125) (lf 7305658335394219212826) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541666164741) (lf 136348502523915) (lf 1071975470918910040) (lf 22541666164741)) (node (lf 837765199679471754) (lf 13690830872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027697860) (lf 954865381221548086) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958517) (lf 8191029983444245594120) (lf 958517) (lf 958517))) (node (node (lf 1187981) (lf 9060433960) (lf 1187981) (lf 1187981)) (node (lf 11215908654132547092496) (lf 1116978477548355612) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 12885770304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 7305604284502109274124) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 1138742) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 105560230330408) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179345) (lf 1117018059967381604) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 7453367392674450538516) (lf 3457325) (lf 3457325))) (node (node (lf 6644129827) (lf 1117019159478976519) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 116559775957036) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1103492970520854566) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 8560054952304818077732) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 8560081975002093977638) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 102258474024984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15637979273) (lf 6040240180) (lf 15637979273) (lf 15637979273)) (node (lf 109412288167125515646877738) (lf 134703731900490) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81000834017446539126980612) (lf 9060433944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 15301640216) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 123151745499190) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456441) (lf 8560036922513145774088) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 10469720092) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 126457528238156) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 7453376395475658784780) (lf 3162383) (lf 3162383))) (node (node (lf 10537361557) (lf 112159246467148) (lf 10537361557) (lf 10537361557)) (node (lf 17248559281) (lf 1035951066443415592) (lf 17248559281) (lf 17248559281)) (node (lf 1035953273856082082) (lf 666609718516678668) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162431) (lf 7305658333195195957270) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 8560081977201117233194) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 112155286732824) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 1008918473160097844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 1103500669518282826) (lf 16040911055) (lf 16040911055))) (node (node (lf 385031) (lf 85771235524636) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 1116978477548240924) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1117019159478976566) (lf 15101206673) (lf 15101206673)) (node (lf 1711434936395595868) (lf 8191246156226359771144) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 83418980732527781374738436) (lf 9328869428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 1035922479140667432) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 14227947604) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522841) (lf 6125012668180596998164) (lf 3522841) (lf 3522841))) (node (node (lf 1302679) (lf 116555346771979) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 1008900880973856812) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 1103490770289606676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342661) (lf 1071957876451164182) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 909835988728627270) (lf 13221666949)) (node (lf 57727649128457) (lf 1026922976333217816) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 136347495645236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007251) (lf 7453151213295266594824) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 85771235967004) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1008892084880834588) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 125356808634426) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753462083774) (lf 7674512144379207122956) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 86871553228934) (lf 116553870131211) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 125351036895272) (lf 12953559197) (lf 12953559197)) (node (lf 6376087631) (lf 16643981402) (lf 6376087631) (lf 6376087631)) (node (lf 3260711) (lf 7969786154746709934100) (lf 3260711) (lf 3260711))) (node (node (lf 105563720745104) (lf 123154631311456) (lf 105563720745104) (lf 105563720745104)) (node (lf 125907840311491) (lf 864785693569187884) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1103492970386636836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293521) (lf 855785094605422618) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740061028098481635332) (lf 9328459800) (lf 8560289158177139441734) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 1035944469373550616) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 12482723894) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 7010456377123196321800) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 126453166161960) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 837755299711893532) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376071239) (lf 954875278302806092) (lf 6376071239) (lf 6376071239)) (node (lf 3350935) (lf 7969732107153134878732) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 918836587893719098) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 1008918473160097832) (lf 12819325087) (lf 12819325087)) (node (lf 15101272273) (lf 16643981418) (lf 15101272273) (lf 15101272273)) (node (lf 3309873) (lf 7969903248337021779988) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 136348770959466) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 94565114265644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 1103509463195516966) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 8560081973902582349860) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 999900283352629284) (lf 286725)) (node (lf 15235113123) (lf 85765396856856) (lf 15235113123) (lf 15235113123)) (node (lf 14564335815) (lf 1008900881645305900) (lf 14564335815) (lf 14564335815)) (node (lf 1621353597059760168) (lf 134702523875376) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 221195) (lf 9060139032) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 125351037190168) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 1008918473160097846) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 6493992579054663139336) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 1138728) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 918820093004709916) (lf 3691421747) (lf 3691421747)) (node (lf 5570617367) (lf 112157300310092) (lf 5570617367) (lf 5570617367)) (node (lf 3211529) (lf 7453250294686092181516) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 1008908580441292858) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475369008) (lf 1008922871206674472) (lf 21475369008) (lf 21475369008)) (node (lf 6913040483) (lf 1103473177297993736) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 828747003898052630) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3391851) (lf 936849888703545382) (lf 1597575)) (node (lf 125355399856260) (lf 136347495235608) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874766020804) (lf 136347495350324) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7315693645) (lf 134706147819630) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 126452897726488) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 136347495776280) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 136347495645238) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812360920) (lf 7969786148149640167432) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 29138736029715) (lf 1116987274648551468) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512780695877238806) (lf 125354795368476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 1008922871206723668) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 8781559983183671934988) (lf 3326223) (lf 3326223))) (node (node (lf 12684861589) (lf 13691347020) (lf 12684861589) (lf 12684861589)) (node (lf 5570601027) (lf 1117018059967332392) (lf 5570601027) (lf 5570601027)) (node (lf 55531981545509) (lf 1103478675124649996) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 828759098526138390) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 936849889374634032) (lf 2483200005)) (node (lf 126455515504774) (lf 126450682724376) (lf 126455515504774) (lf 126455515504774)) (node (lf 112163810721930) (lf 1008922871206674484) (lf 112163810721930) (lf 112163810721930)) (node (lf 974931) (lf 1103509466953613406) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 918820094950866972) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 7822194192156302082076) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 8486421110491804434490) (lf 5704933395) (lf 5704933395)) (node (lf 2007229) (lf 5534689831825006821388) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 126453166161972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276699) (lf 102258474123304) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 123152416637018) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 7305649324896429572116) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128323) (lf 954857684640120876) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 101165137092630) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 7969930271034297679894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 9059893259) (lf 936859785516154954) (lf 319495)) (node (lf 90068884478223274941366282) (lf 105560230330392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 15301640244) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859795) (lf 6272568599774962565128) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 9060122664) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 1116978477548339228) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 112163071557696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249018081) (lf 6272568601973985820684) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346069) (lf 123154362794038) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244511) (lf 1026922976333217832) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018385) (lf 126458870415456) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 909828289731313684) (lf 3162411) (lf 3162411))) (node (node (lf 123158188490896) (lf 1117015860944044043) (lf 123158188490896) (lf 123158188490896)) (node (lf 15369674949) (lf 8412634126500250615852) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941383) (lf 1103478676869480486) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 828753601907441700) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 8560226089090658467876) (lf 548875)) (node (lf 55528894275619) (lf 1026906483658555416) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564253833) (lf 125355869110316) (lf 14564253833) (lf 14564253833)) (node (lf 16712016103) (lf 1103496269726875696) (lf 16712016103) (lf 16712016103))) (node (node (lf 1269899) (lf 102263909990424) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1026943867054456856) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 116554273030198) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 7969732104954111623176) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 837764092583575563) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8412670146501176623132) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 8486511192379956658252) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7453277316283856453644) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 1116994971229945914) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744825) (lf 1117009263874179112) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024035) (lf 1103490769484300296) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 6125057705276382412822) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3244399) (lf 1071957877524906022) (lf 1335443)) (node (lf 30239321546787) (lf 94564040146968) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874766020744) (lf 105559156588596) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906676909) (lf 1103509465208782916) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 1105944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 85765531172892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513262256791076880) (lf 15033172022) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9445854496202495295672) (lf 936849886690279432) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 29139004497941) (lf 9328574516) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644571321) (lf 136349911810076) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 8412724220483030745172) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326229) (lf 6272568606372032331796) (lf 3326229) (lf 3326229))) (node (node (lf 2080595991) (lf 116554273030155) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 16643981352) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076773038304280612) (lf 1103492968776024076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 882806692101259286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 8191246178216592326704) (lf 10000343173)) (node (lf 57727112241189) (lf 116553870131224) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 14227767348) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 5534689829625983565832) (lf 1007667) (lf 1007667))) (node (node (lf 1695889) (lf 85770967400476) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 774704904928591900) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 954865382698156090) (lf 14295916739) (lf 14295916739)) (node (lf 17248805055) (lf 6272559594774731063308) (lf 17248805055) (lf 17248805055))) (node (node (lf 116558702747780) (lf 136348502523956) (lf 116558702747780) (lf 116558702747780)) (node (lf 855787295844155546) (lf 125351036878888) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820749) (lf 125351439925338) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 6494001592850987663380) (lf 3440925) (lf 3440925))) (node (node (lf 12953313437) (lf 126452897726554) (lf 12953313437) (lf 12953313437)) (node (lf 11953868503918561476612) (lf 94565113970732) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 56631493189671) (lf 1103473179177041956) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293515) (lf 828752501724708890) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 112159246352395) (lf 1044949475108126800) (lf 1368199)) (node (lf 6862972516324592599178) (lf 1026932871938015256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 136347495776308) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 7305586267904576503816) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 102263909990440) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 85767947206684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 12885639232) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 6125012663782550487052) (lf 3187075) (lf 3187075))) (node (node (lf 1261056275853262868) (lf 9329000502) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11732417495893935505438) (lf 918839882200645672) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457348688) (lf 136354475212896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326251) (lf 1044936278552674324) (lf 3326251) (lf 3326251))) (node (node (lf 6644080675) (lf 15436144742) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311429) (lf 8265096202707324796972) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 1103486373450989606) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 8560036937906308562980) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 7305703377987562766374) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1116978477548142616) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027366537) (lf 136350985551916) (lf 14027366537) (lf 14027366537)) (node (lf 61030076604459) (lf 1103512762401538096) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 116553869885451) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1117015860944044056) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 116555346772022) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583272) (lf 7305658325498614562824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 94567060422700) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 9150539909450900865052) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120967257) (lf 8486529206778466173004) (lf 8120967257) (lf 8120967257)) (node (lf 3260685) (lf 936849886958714892) (lf 3260685) (lf 3260685))) (node (node (lf 1279072873654468620) (lf 12886040640) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953559225) (lf 737320) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 1103503963624030216) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 7969732112650693017622) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3482023) (lf 8191327237512327004198) (lf 1089541)) (node (lf 56628540203047) (lf 11543085080) (lf 56628540203047) (lf 56628540203047)) (node (lf 50032947060803) (lf 12885426228) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 1103503967784779846) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 85771235426332) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1026906483658653724) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1117018059967332406) (lf 15101206733) (lf 15101206733)) (node (lf 1007725) (lf 1071957875511640072) (lf 1007725) (lf 1007725))) (node (node (lf 46732801155093) (lf 116553870114827) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 918828887084204072) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 125358553464916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 7305586274501646270484) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 1026937272333533268) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 918828887084269612) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 1103473178103300116) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 972878684648833046) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 1044939579503476798) (lf 11074117765)) (node (lf 26940786647049) (lf 918836583665713176) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140421) (lf 126450683035700) (lf 51132727140421) (lf 51132727140421)) (node (lf 111830139851395718072385586) (lf 6493920521460625080328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 1026906483658555403) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 918820090991247388) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 12482986042) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753999085790) (lf 7231790286609372577804) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 3691192343) (lf 112155286749191) (lf 3691192343) (lf 3691192343)) (node (lf 12685107373) (lf 112155286749224) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 1117019159478976602) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 828755799856988180) (lf 3162407) (lf 3162407))) (node (node (lf 15100780689) (lf 1026943869403299936) (lf 15100780689) (lf 15100780689)) (node (lf 13758931139) (lf 837764095804915756) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118569510) (lf 134702523777060) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178833) (lf 7969741122048971030554) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79790579942186610048679940) (lf 85770966892568) (lf 1044957171689521246) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 1117004865827602456) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1008908577555300406) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 8559964864919107715080) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 123154362794024) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 7527109337371195686940) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 136352327729216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 7453178237092054122508) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 136348502523958) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 12885426216) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 136354743648356) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 7674728321559367811092) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 868363) (lf 11208532131) (lf 11208532131)) (node (lf 6912794691) (lf 9150539918246993887276) (lf 6912794691) (lf 6912794691)) (node (lf 9076870068535266164902) (lf 1103496269055787046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 828759099465662500) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 855785095410728998) (lf 1335429)) (node (lf 125905692565667) (lf 116553870016536) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143185) (lf 123151745204276) (lf 15638143185) (lf 15638143185)) (node (lf 1941613) (lf 134704134553680) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 6039994379) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 1117018059967332376) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 125351037190198) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 828755799051681800) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 1026915282100977708) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1116978477548650524) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 9150621000632472748108) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211535) (lf 7674755338759085572108) (lf 3211535) (lf 3211535))) (node (node (lf 10537361549) (lf 112159514902604) (lf 10537361549) (lf 10537361549)) (node (lf 9445602264933595545776) (lf 15033172008) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 7969741119849947774998) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3506547) (lf 855785095679164458) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 116553870114840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 112157300195380) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911023) (lf 1103509465611436106) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 85765531074571) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 774704901304713244) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 868406) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 8560181037701221892104) (lf 2105589) (lf 2105589))) (node (node (lf 83418980840614172431630340) (lf 123154362794036) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 94565113888808) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 1117009263874359380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162395) (lf 828747003763834900) (lf 3162395) (lf 3162395))) (node (node (lf 1564831) (lf 116557561544788) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 94565113954348) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 1103509461987557396) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162439) (lf 7969849206241004863510) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 972886383511928902) (lf 13221798021)) (node (lf 10920940888539839889416) (lf 102261695397912) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 100344827939109294114947084) (lf 123152416636980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007219) (lf 8559955857719852957704) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 10469212171) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1026906483658752028) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 1035930175990972474) (lf 48933972254741) (lf 48933972254741)) (node (lf 135255903944894) (lf 7969660049559096819724) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 86871553228934) (lf 116557561364534) (lf 86871553228934) (lf 86871553228934)) (node (lf 12684992669) (lf 126450682740776) (lf 12684992669) (lf 12684992669)) (node (lf 15101321423) (lf 8486529217773582450784) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 8560081965106489327636) (lf 3309863) (lf 3309863))) (node (node (lf 123155906789520) (lf 15033491552) (lf 123155906789520) (lf 123155906789520)) (node (lf 125908377182403) (lf 105564659515436) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 1103500666968145956) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 972878684917268506) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740061028098951421958) (lf 94567060045848) (lf 8781650087062056714310) (lf 9740061028098951421958)) (node (lf 59926403964941) (lf 116555346771992) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 1116994970222805046) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7305604282303086018568) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 9329000488) (lf 1450129) (lf 1450129)) (node (lf 97318457409680) (lf 102265050841116) (lf 97318457409680) (lf 97318457409680)) (node (lf 7986733145) (lf 116561923440716) (lf 7986733145) (lf 7986733145)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 954865384644313146) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299262110) (lf 1026932871938015272) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17248821465) (lf 1103458883646619656) (lf 17248821465) (lf 17248821465)) (node (lf 3326257) (lf 7969930269934786052116) (lf 3326257) (lf 3326257))) (node (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (node (lf 14027382981) (lf 11543461932) (lf 14027382981) (lf 14027382981)) (node (lf 57731273498665) (lf 1103512761730449446) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539291) (lf 891813892295540772) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 1044936279626416164) (lf 548869)) (node (lf 8338730055520019054755) (lf 85765531074584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077639) (lf 123156845821996) (lf 15638077639) (lf 15638077639)) (node (lf 13282196222757368004648) (lf 1103489672657010736) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 352267) (lf 9328574488) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 7114276888) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 112157300195382) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 828752500516749320) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 136348502523944) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 112160655638556) (lf 3959857203) (lf 3959857203)) (node (lf 6375923735) (lf 13690945612) (lf 6375923735) (lf 6375923735)) (node (lf 3227913) (lf 8191120057635816423436) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 1026922976333217803) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575613) (lf 1026937269984591912) (lf 12953575613) (lf 12953575613)) (node (lf 7181475939) (lf 1103478674856214536) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 7010456384819777716246) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3441003) (lf 972878685722574886) (lf 1204363)) (node (lf 1026915284114751620) (lf 94561490010136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882010476680) (lf 102261695397940) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315693613) (lf 1103490773108179006) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 126453166161944) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 16643981336) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1026943867054456886) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360888) (lf 8560081958509419560968) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46730922074131) (lf 1116987274916986924) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503480342) (lf 9150611967044938924060) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930389) (lf 116555346821204) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 5682272796012252938260) (lf 3195157) (lf 3195157))) (node (node (lf 12684861581) (lf 1117004866834595916) (lf 12684861581) (lf 12684861581)) (node (lf 6644342851) (lf 15435874344) (lf 6644342851) (lf 6644342851)) (node (lf 59930430971941) (lf 792710508485935116) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408193) (lf 7969786155846221561878) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 972878686393663536) (lf 4630683653)) (node (lf 1035923583015338118) (lf 7113965592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 1026937269984591924) (lf 113263322349706) (lf 113263322349706)) (node (lf 974899) (lf 1103512766159634536) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 954848891969896476) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 774704903854850076) (lf 7449468967) (lf 7449468967)) (node (lf 745555) (lf 112162668904506) (lf 745555) (lf 745555)) (node (lf 1941693) (lf 5682263784414951669772) (lf 1941693) (lf 1941693))) (node (node (lf 116558702747794) (lf 9329000500) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911211163) (lf 105557411659816) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 15033172058) (lf 6510321749) (lf 6510321749)) (node (lf 3326235) (lf 7969732111551181389844) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 123151745499147) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 1008900880973873196) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616135) (lf 1103490770423824406) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 8191327228716233981974) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 9060024331) (lf 972888582535184458) (lf 581639)) (node (lf 102816082665643) (lf 12885426200) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1117018059967332404) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 6493929528659879837704) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 9328558120) (lf 3288473613) (lf 3288473613)) (node (lf 26941055115281) (lf 837755296490635292) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400518164) (lf 116561118134336) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249018049) (lf 828744804203675660) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945346057) (lf 123154631229494) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211743) (lf 102261695397928) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 9150621011627589025888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 936849887495585812) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 1117015862219309152) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 918828889097732140) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941351) (lf 101166210785318) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 7305658340891777351716) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 8191327236412815376420) (lf 286739)) (node (lf 29140078370853) (lf 1035913683047514136) (lf 29140078370853) (lf 29140078370853)) (node (lf 15637995657) (lf 9150611975841031946284) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 1103500667773452336) (lf 16712016101) (lf 16712016101))) (node (node (lf 1400971) (lf 112159514787864) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1035951066443415576) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1008922871206674486) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 8560027915313891016712) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8486457122796149047324) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 1008918473831350348) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 8560081960708442816524) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 105562445135936) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 123151745499176) (lf 12953575601) (lf 12953575601)) (node (lf 7181459523) (lf 1103492968507588616) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 6272631657866327261206) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8191246172719034187814) (lf 1597587)) (node (lf 56627600613411) (lf 1008900880973791256) (lf 56627600613411) (lf 56627600613411)) (node (lf 1044953874766004360) (lf 1008911876090232884) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906480301) (lf 1103512763743715396) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 196619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 918820090991149084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448525) (lf 1117015860944044086) (lf 14027448525) (lf 14027448525)) (node (lf 1007723) (lf 972878683709308936) (lf 1007723) (lf 1007723))) (node (node (lf 46731190542357) (lf 102263641554996) (lf 46731190542357) (lf 46731190542357)) (node (lf 2031801) (lf 94561624227880) (lf 2031801) (lf 2031801)) (node (lf 51133398212635) (lf 123159530176596) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 6493929535256949604372) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 116557561413716) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 94561624293420) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1103500665357533196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 891813891356016662) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 8560226095687728234544) (lf 11074084997)) (node (lf 26940786663433) (lf 6040240152) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688581) (lf 1117009263874179124) (lf 51132458688581) (lf 51132458688581)) (node (lf 811091) (lf 6051198663690790535176) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 85767946993675) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 94568469331996) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 116560715481146) (lf 14295916691) (lf 14295916691)) (node (lf 16577847519) (lf 6493920523659648335884) (lf 16577847519) (lf 16577847519))) (node (node (lf 1677910035) (lf 136348770959412) (lf 1677910035) (lf 1677910035)) (node (lf 846779546229620890) (lf 426024) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820701) (lf 15301640282) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 828753600833699860) (lf 3490077) (lf 3490077))) (node (node (lf 15100797085) (lf 9060565082) (lf 15100797085) (lf 15100797085)) (node (lf 11953940561512599404548) (lf 11543167020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 1103475378200330276) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 7969732114849716273178) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 116557292929035) (lf 999917876880851032) (lf 1630343)) (node (lf 783720904639398026) (lf 1035940071326973976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 16643981364) (lf 130306155323533) (lf 130306155323533)) (node (lf 958565) (lf 7674521149379438624776) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 112159514787880) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1008892084880850972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109380) (lf 123158187999296) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275853262856) (lf 1105974) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11732417495893667069982) (lf 954868679756480552) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 126459138850916) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375405) (lf 1071957876316946452) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 15435874315) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 8412670155297269645356) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394278) (lf 1103489671985922086) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 7453250307880231714852) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 7674638259462424887334) (lf 1106053)) (node (lf 55528894341157) (lf 94560953106456) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143173) (lf 105557411676212) (lf 15638143173) (lf 15638143173)) (node (lf 109412288176133265261609034) (lf 134703329247300) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 80999653353768227677749252) (lf 116557561364504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 1035953265466703896) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 14227767350) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583256) (lf 7674593206973476683784) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 94567328858156) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 1008892084881145884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510288921) (lf 1026932872340865100) (lf 6510288921) (lf 6510288921)) (node (lf 3293453) (lf 972878683977744396) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 954875280248963148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559217) (lf 136347495645224) (lf 12953559217) (lf 12953559217)) (node (lf 15504007363) (lf 1103509461182251016) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 6494001593950499291158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3359091) (lf 8560262118987189125158) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1116987273641295896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 954875276826345524) (lf 58829979623499) (lf 58829979623499)) (node (lf 1648378493627121710) (lf 1103509465343000646) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647185) (lf 85770967089180) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 85769020833820) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 126450951569462) (lf 14027432081) (lf 14027432081)) (node (lf 1007709) (lf 7969849198544423469064) (lf 1007709) (lf 1007709))) (node (node (lf 46732801187861) (lf 116557561364532) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 954857684640038952) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961242) (lf 9150611997831264501844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408153) (lf 7453160227091591118868) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 1026937269984591883) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 954857684640104492) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1103478675661520916) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 999900282413105174) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 909834889216999492) (lf 13221601413)) (node (lf 57727649128485) (lf 102260621656088) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 7114276916) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 828743704423596040) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 1026906486276390940) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 954848888547082268) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 123157785346106) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753999085758) (lf 7305577262904345001996) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 3691241495) (lf 112155286749195) (lf 3691241495) (lf 3691241495)) (node (lf 12685107357) (lf 116553870131240) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034719) (lf 868442) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 7969759133148945661972) (lf 3211559) (lf 3211559))) (node (node (lf 15101075613) (lf 1035951068658057312) (lf 15101075613) (lf 15101075613)) (node (lf 14295802051) (lf 102266124582956) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643271) (lf 1103489671851704356) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211601) (lf 828755800259641370) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 85771235328024) (lf 1071984267011932264) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 116554273030168) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 1026922976333217846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007269) (lf 6125012661583527231496) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 123154631229480) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 837755298638151708) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070629994644) (lf 954875277229064268) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3318163) (lf 8781343810401557757964) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 136348770959414) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 954875276826345512) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 15435907174) (lf 15101321425) (lf 15101321425)) (node (lf 3211569) (lf 8560181044298291658772) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 1138794) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1008900880974168108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 1103500667102363686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7305703376888051138596) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 882806693175001126) (lf 1597573)) (node (lf 94569074278532) (lf 125351036780568) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335753) (lf 125351036895284) (lf 14564335753) (lf 14564335753)) (node (lf 7315742821) (lf 134704671424600) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552868493) (lf 9328869400) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 126450951569432) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 126450683035702) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185305) (lf 7969759126551875895304) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161240211) (lf 94567328989228) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 8412724189696705167388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865689) (lf 13691076684) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 7969903243938975268876) (lf 3244303) (lf 3244303))) (node (node (lf 12684861595) (lf 1008918476045942860) (lf 12684861595) (lf 12684861595)) (node (lf 1597507) (lf 1117015860944044072) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 666609718919331852) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277119) (lf 8191102048734865047574) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3539315) (lf 972878685991010346) (lf 1409392645)) (node (lf 95668720124038) (lf 6040223768) (lf 95668720124038) (lf 95668720124038)) (node (lf 927853687049044106) (lf 13690830900) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1103512764146368586) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 85771235541020) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 774704901438930972) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 136347495776310) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 7969930263337716285448) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670547) (lf 123154631229492) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104749883086422042) (lf 11543085096) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 136353669906516) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 6125057704176870785044) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 14227767307) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 11543150636) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 1103472078725873686) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 8191210135125922136086) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3506557) (lf 999907981276201030) (lf 1105927)) (node (lf 1400875) (lf 12482723864) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 15033172020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 5682272789415183171592) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 10470121500) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1035913683047710748) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 136351925076026) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105593) (lf 8191020978444014092300) (lf 2105593) (lf 2105593))) (node (node (lf 10134634630) (lf 9060433974) (lf 10134634630) (lf 10134634630)) (node (lf 864795044787617948) (lf 7113981992) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101321375) (lf 125359358771296) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 855785094202769428) (lf 3326247) (lf 3326247))) (node (node (lf 123158188507292) (lf 15033171979) (lf 123158188507292) (lf 123158188507292)) (node (lf 14295867589) (lf 7822338316140471222316) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526599) (lf 1103509463061299236) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 1044936278955327514) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79174032212100) (lf 3489857543) (lf 8560289168072744091736) (lf 79174032212100)) (node (lf 26941055082509) (lf 14227767320) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 105559156588598) (lf 5436465227) (lf 5436465227)) (node (lf 991351) (lf 7453178234893030866952) (lf 991351) (lf 991351))) (node (node (lf 1712273) (lf 327687) (lf 1712273) (lf 1712273)) (node (lf 105564995960976) (lf 7822338307344378200092) (lf 105564995960976) (lf 105564995960976)) (node (lf 6376071191) (lf 9150539935839179931724) (lf 6376071191) (lf 6376071191)) (node (lf 3514795) (lf 828753600296828940) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 954865384912748602) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 112157300195368) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 1103463281693196296) (lf 17248821457) (lf 17248821457)) (node (lf 3375413) (lf 8560262109091584475156) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 16643981323) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 1116987273641672748) (lf 14564253893) (lf 14564253893)) (node (lf 66527500754985) (lf 1103478677137915946) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 909828290805055524) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p33940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c3bc407780c201da8b5c061007a01da1b7c1ab0192036c1b7837f05fd1d7603091910ffe1d7411b800f000a45aa8c8c0610e161cd48c85189a31208ea8f5c7210f3f20bc3cf51e981b60bfa8f3c27505f145c600a80c322e21bba3b5c7ff0ed545de0479176a3cb043c8f1c06b039205723dbc8410f6d47860fb82aea3bf01ac8eec1bb02b91f163d187c4a3b70e2417f50f7834643da3aac7550185476602a829523af07dc10f51d58e3a030a8b9c337018645cc0bb51d387320cca8e8cae10709473e347832ea39b0184072809700ee472e3838712a39304340ac4263866e098a8e3c53f098e155429b515380da454a8dfc0db237d47160438262a3870b941c251c181fa0e648db479390b21e4a8dfc0c905fd46f607e82fea3771f743d187188e2f1dac3ff8716a37303f48dbc2cd05fd467e04580f5053a467a570c8470f51291e8da8a47189604bc57051b5a36a04b409a8b10a36b29f409b8a10847f0b3411f51b38d2a46c635d884510b2215a8d7c069009a45320afc06b021e057a34bc66d0986147c2a086968dff1bfc3f35153859a454a884d1090ad51fd642c87f4908f212442347238e46030a3f0c8590fc146b63398307062d46ae1838314a2af03cc8ab47278e4e214c38251a98932038237dc0f10df5468633991a082b701ac0e3815aa34f006c8a651a1860e46823b2c8510ec946960f785cf04791d664208758a347071c0b0470790821c1a0b0c06b02c1468618a913706791e4643187908eef03fc2bd81e28ecf1d9c3bb82ec8e23214c388515ba2b60bb2855c6550d7642ac41b51658caa4594405519f80aa02a28cac08700ca07bc8ca82650eae46764298766a31346243ac518580ca46523e0c0c301321d5638d88510e1d1bee045804b01511bde3e280c30df61c92376c7550eba1bb437b87030f86461238fc71f01851bce061871b0e3e1bb437987030f8246168c28078a337030c1fb871f233321043e051978eba1ffc3e1519583de08e28c9c1a303b5464603a800302b11dde4298776a31f013403f518d8122462e24980e0a30f461c061473190821cc28c4c8410e3d461e39090e102b11dee37b877aa30b001c1fb51578116068c8ab472f90a21cba8c1c213177d456603a80c322b21c0a8c0c2d922ff01b411f4743905e1d0a8bec38b03b545a68b48754a2f706b40ac517990a21d5239fc8530e7d45de0fb82728f7b21443de517582f2030c8b9c73f22e3214c38e4189811a06228b7c0f100fd45b6087815a8e671ccc417875aa2d7056403a872f22d32144381516790a61c9a8b2c863106d08a60478228a1b3024486c51638dee1d72412c859104945863ae80c30dee1c8a114c2d504e10886110801d04510636046818ca2bf07bc11b418d822e06328aec2eb22b7030c3ba915990a21c6a8abc0530151455603682d922a707d411f5151803e453e018821e90ab215435d514d81f201fa8a5c08d03191e3e33c83df09dd1c06380878ea26f44dc3c8514983fe080433551478cea14a430686a48d2f138c3f386970dff1bfc42651458cf21b228a1c09d08f545060ba8192a24b44943c8513f908a1e0642c87808dfb211c37e87a9070144f637687d5095544ee0fd8032a27307dc02a82228f4b0e0c19187a50f17218c3c547838f060e0c37e87a8a26f218c3bf5135862e436e35d90db0f0544ce3368696a263130488b512f82aa0c8a896c30504660c8241dc83b0ca91f8e42487e28fe71fcc4318748a2571a2436b47398dfe1ce2894c7df224f218c3f9512590c6210a891c7df0fd7218c3f5512186960d34186826ea23f1d3488ec8490f05446e016802f0b35446610282d704dd445e343851702aa142288ac6592165444e16a826ca2230b4c137510f8c560fa4239510d879a00543d988510dd5442e34985672213211c4248804a20f19dc27751058dbe1a9a881c1f903ee0d3a880c34b069e023c0fb82d504dd0a4e0fb829304d943fe25090caa1fb0dcc1a550fb80d203ec03f443f876e10fa87cc09109360edc22350f7821e050a87ac143005a0892879c2ed21e31d544288774a1df0d541a750ed819203342b050eb8d121aaa874c1c90ac10bbe15d82ef06da1dd43cdc8510f35439e37190e586b21b22871c0cd01ba0772870c82f0e65437e06980d90065437635d880f21b7212442d41fb83f207ec33550d9893a111a86bc06f0d4a1a2c1fd50d5982a0d5466f50d381f206ec0ed50d1894a0382867c11509a1433624b90cb837e1582356c6e70d59432607c81bb03b9431e07c90c580d201fa0f2c10f0289077e0f280c903bd430e33a86890d51430607e90bf87320bfa21fc091093610fa2bfc57f0d9142f60df81db03ba42ee37486c8a17302441d88463092610fa85bc6810a421a5a85ac35d0d9142ce1ad86c8a163150c35884370c4242be29a90ad8d761fcc855c86310a942a616b8270a14f07f413650a58cda1a542d690a3908a203642c880ca1430a1c84fc6bb0ee620d442e465b8cb6427631786c8a1371ac42a184370a7542662f48246a12f12cc25d80e0a12b19b433f85190d2d424e08f8186a123199433085f30bda0b6c11f508f8a2a1444697508d8cda1a0434b508b899a133c01950898cda1a5c3238314a10f188c5d450858d660c2c1b1833a848f07f41698246a10714fc3588555098e14d2349c66d0d25) (ReplayFast.packedGroup 6 0x115c93cc07724ef472c04c52758fba12b2939c03700ed49c616882f8a45701ac915526f81b6076a936c38f059e46f2935c57703c149a601d8076a4cf0cdc0d78176a4cb0e2416782fea43f0b3c0e5921ea1a3072c86852638472498600983f6a4bf12841fd50d185ba434292ec70300f1496e183833aa4b3115c04c5257819603241be52558982491a152c2a7054a1b22879c79110a91d5e15c85c921e608e2303c2390eae1d7c3da882107a21444303525389ba04ea928c72b0de9493e1d783faa49b1c0c03e524b8b8a0fea924c70700f1491e37c877ea4430dfc0f152178b96481e1d083f6a22b15fc0f142ad89460382154c2ad0d8e0aa242ec3e10c5644542dd46a1806e21721c6c38d0d41480e3808654a3ff0e2c19451f3a40601e21dac6bb0f5e0e0a1d9c3b5076619aa8f8c055054e11c405651cd83622022350c6a10655469624284aaa3431b7c8615197864246563c5877e8ecf0adc13b81eb0ece09928c7c04d218942ee02981a3217546268cb83f68ab706dc2ad516180ca458287ac065231143c607784aaa1d702248f950d7890e485a431c2b921e11bb603386ec84c7021c131486181da12a242fc0672349217604191cc90b319d486b48578cea43aa429c05921e921460379220909312048ff48418106481a41dc2bf232920d635991a09067016410f407980c201e203ac06100e901ee030807a8c371abc30d46198d5e186230bc6af0c2d14f6358853c8a731ac429c45358d6214d22d7c66f0b5d05de0428176846f019411b409b8106026a132c08704c905e6042817882f702140bd43f780ce0fda04bc083012d10ee044843a847b019411e423980ca08e211dc0650475056603181588873022421c40998106026218cc67306310c5e3398316863719cc18d44e78ce2139a272c67109c9138e33884e2862b19cc18a46958cda1a5219dc6b3067514ee358853a8a6f1ac429b433f8d660cfa19ec6b306791a66336869889c319c427045b18cde16c22d5c66f0b5516b633785ac906301ac8c7482f909220ea3f7c8490fdd203e424880e9057216442b474b90b21d2a378c8410de12076420881c8ea721043a9472990821ca2404c85123e11bae42886ea8f8f214441547b190a21f1a3d7c7b10f5d1e663d887988f131ec43c447638f621d8a3a8c7b10ea11cee3d8873a900f202440347fb90121fea3f3c8090fcd1f4e40487d28e9f20243a74829906a20a240dc83510351f4641a87d0902320d440846f990c61be2411c8631045205e43188168f471e8c41948218f4620823eec7a30fb91eee3d187ba8fff1ffc418481f8ffe207a3f8c82f0fe11bbe42986ee8f6b214c3da46bb90c21aea42dc85f0d75215e42b86ba907f217435d483d90b61aea32ac83f0ca920de41e86548df320dc32a40158df2005237ac6f500291bc637880148ddf1bbc00a46eb8dd60052922c337035e0b041b5515f80ca457a8bdc10d00c645ea11fc06d047d46ae33991aaa38f1ac48e351478d16451a88cc08f223144460479110a227023c88951058cea4412149c08f05251ab633a86ac8163022c05840ad811602b22dec6770b794266036909888830244220444581221112121c06d048509060368240848b01b41224273811e09ca136c08f04d909be047826e84e3023c13850a7811e429a352c6750d4913c633c84f08157022c05540a9811602a2057c08b015d0576035815c8b7719dc2dd45c38cee170a2dfc6770b7d170633b85c089ef19e427b44f38cf213ca277c67909dd13d633c84f48d4f19d435346ab8cea1aaa354c6750d51424e0469092830f02340c34185811a06120c5c08d0315091e0368246a4871b8436452418c561b2272dce5b0322392a8b6c06b22d91dce41a8772a47f11bc2bf50bb81e6022c05580a903b642ec3178359055548f68da8c26a47706ec0b050bb81e6022c05580a903ba076c31782a52175469e03581bb234d45be025806b22dd42763748359213948e612482eca3d718bc23951c9835e019418e91c8a19b15dc86650bd837e42f41ac81da8ab7156c8f58370a46f06fc2ba81dca46b15d40ef43fb80de0fea3d0c7ff0f411f3e3d187cea4671c3c39ec8510e7948c604180e704fe010404b522f805e0fc2916c2132149477603691dca45706ec070522980620fc28a6c06d009e4532913c1f5044943ee0fa8222a153013c87d4721811e42a2061c72101854896025806922dd488e02790c6a443040424a80e0a43f040490ec49701c101fe011801d00fd469e8d3815ca4370b4417f472b905e1caa89ec27505d91c6e061913d0e3548663de8702a42f018404486f7240143c603090f08e3b030c3e4871ca3134624061515f857e457a3e4c8530f91485604782cb01c1110e0488442a42703f4070521180c2030c38d88510e0601e40029160a41f03f40ee44478122111a906c06d059a0382905c0cd01be0bf23aec31d0eb9482634390aaa3fb47f42235207806e026a902c0cd05fd480e3838768a3e703ac24391f2a1e3093c17890f122bd480623f806107520fda8ffc06107ed47f601280e0a3f7023c16b82730062127c22347258e4a030a8fcc0c923ef036c17e51f58e0e1f628f9c25b0de7018437951f18e36030a8f7c0c30e3621443818078a2c3458411c51eba3d6030a41cc8591072195203ec06100f947b602c8142a323)) (q (ReplayFast.packedGroup 6 0x17648954835863a092c41a48d7811a39dc18e838b1cf5232e096893111ce24ec0ba8155011a3e0c1199147128922ee013801902860344014917f117e21dc45d88b50a52055497b914711ae089446c821304663e32461c0270032050c6e5808f011a232c45f88c310ee3c9c45d48cb804e00640a180d1005245fc6e588cb11da3cec44648ed9196009c00c814301a200a48bf80c5218a372c49b88ed02aa3cac726824f07323cba49bd3931197254c4968307062e1e1c3a788cb0a8a258a465c19302ea258a0b5c8cb02d6254c44388bf125a257418383170f0e1f9c2a793909197232c49b8883026e225a49bc12f025a24da465c877117604d4465416b92fe05ac2a7854111a125fe01380190286372c047808d112e25fc49b8f2786163cb20b5c0d1005245fc6e5939711860c2c45d83170f0e1ce443b80270032050c06290c5019e023c046838b03ba05ac29593951e4d4e5e013801902860344014917f018a43146e59393111a24c44768305062e1e1c39c87e7272e0e641c5816b0a564e54795824f1e5d4e569ca8167063a3d420b5c16b1cb20c747285397a62226129c9c0270032050c6e580d1005245fc9c98f3a9e4f3c9c79953959cb2059c7b853938616023c04693951e5b0c5c3bf939302aa3c9e79683371e4d4e56046893b02ea0554793539386161e2c897c687225d3cee185808d1106227c18b81750efe3c9c79d8791063a0cf29c8c4c10a26138a9c7c54f0d0e0554289812f0a12448c271538d8a9220f29c5c53f0d754e2621b861aa70f138c7e5c3171f931e243f44eeb8116023c0468eeb1f9209e47e553858116023c1cc82a8a1e70064014821e9b97033c013815c867f1acc047808d067e372c879538386b2022c00c808f0052439c9c0d2a905614dfe41f88110b554df64148618a55f121c957537b803200a41125379a59e18624a3c17513a1242e4858623128d4dde3008904840b1acc10247018d021c029b5c78926d51c0619191330e02213a4b6c62312d94dd61839134931f0d8c371898ea6e700dc03b91cb10811e96340830b06c61e929b8c6ff09c54dbe21b9066a6db034406282fca5cf4b9c41e52ffa5fe13829b5c84f0d294da61669360a6cf015c05642838ce61e04415828306350816311826110aa1e4419d42038406081433553658d821af4186866b040a0d3a9b1c087056e1c8a9b0c1f504814d7e03281e90dd54d76044848910114d6e12d902aa6b30b140db871ea6af03f49aac1bd01c14d4e1cc82faa6a303f49a7c1bf01c14d3616582fca6970b2c146826d83ee09b29a4c1bd059e0e3c1be43398d660ce441c5347a1461a529a2c5870b5d4d0e226844b1da94d06336933fa362423299ecedd02ce3b12354c3290d510c9e07f80f31db50c7e18f8647064d1d9e30a8766a67700dc2268098a67314cc21c471784f21c5a99bc05902911c5e04b871723894cd62f48240a66706b40868176a66347d4255532fa396025a996c80710b5494e0239252a657023c16a80e08e4f13743938076a65304140868ec68e4f1c9c09d446f88de12f2993c11d22954c963778704a64701742db8224a6430adc0f5827704c94c7e24785c707ed4c7608b815ca637070c1a382d506f9444e1a39112a6330a8c180c0f501590bee18080cb05f54c5e6379315969e180463253138b0a16b2988c4c10a1e138a987c6e70d91051e0a6801b028d4c361ef84f6a61713bc984c6650b754c1e07b84bca60b03dc05653038d4a197c2de5301860a1e2418a52ff8fce216a97ec53f0ad54bee30f92c2a5f31f8440685ab0c9e138297bc3e509ed4bd63748580a5e720fc414861a8edf208c3b752f187d217023cac795223a46b2977c51125d2138a976c8030acd4bae1e184eea20f0f9488352e98fce213489952e78fc6138a972c3e108f54b8e3da87d6a5c3211489952df8cee490296ec14109e94b6e2ca859300654afe2a592bea5b30d5436452b78a824ada96bcae107054b560ea81cf01c14b4e09b8196a5a3144496052cf905220fa966c36107054b2e35d864122654b268d88692a58f0c1c19f52c583ee09ba961c089010e4aea960d1b122654afe042808303294af68e387f7108e44ca95dc5870c354ae624f863ea56f130c29d52b58112122c40452b3811603cc0704fe18036087a7dfc6c708e53e2602b80aa9f0f3e1c0d68fbe9f0f3e247c381b51fc13e260d981af036e3e22935c0ff24d53efe0d881af1f7d4ac612d92af87524ab61fb921900f14aae25081b9212607542b0521d837e03fc90e52a98cee0892953c03d01d6096c03c52a5807a0fdc90c8076a5473c942e78f1aa543012c055529f822e477a94ec1c1022e061294dc62f08f14a660d9831d02b14a5e074804308ae026a94ac0fd1ef6464a949c1bb071e078a150cf7b22ae068c02982a30542077c0a686790afd4a4608082fca51f00ec03c4fc3805e044c08a83fb0bbf177c2f2866a9f63057c7d84f7ba2ae068c02982a3029a19e49444f379e6e058c0b48fc29e6f3cdc0b38f7aa3d347a40ed43bb87760ee43355173810e0b048b9528da2d208e2399c31d23921ccc11b528b859e0e249415287a50e4a261cd83970d914a1e0d3857f05fe0c0406f80a709794a1641787f70a690be616780fd071e0be2941c10105fd4a0603581c701c149fe2bb81e2a4fb00b40a1527b806e) (q (ReplayFast.packedGroup 6 0x19d406c80d5018e01a400b802307320e540ee86c9097a2174317822510fa23e4402890890fb3d047a5825b1c9d20161078213123915a64be8569127a04d445045698a8e15a440188050f021fbc43e89292262220243ec13523560824107821310fa4e7c451497d92fa24bc09a88889d173d7472a82531e9939be037806908520f0c73788f511e223a49d386870a8e1304284912309c139be74580d7018e01b40348fe90b7239bc7609033049e42fc8274e6f8d124e74037806d00d601a48068eb91cde3a5c2e588a502aa25aa806c67501ae031c036825b04a6405c17f90e705f93fa69cc8e8b80da01a480690451fd2094c745504580da01a412682591d2d403603680691d8240cc125900ca0031b7c344867501ae031c036806b00d2441420e93a31f66409475693a7049e092c822900105fa0e5c14f86c8a74f21e40aa88e8a74b093c1258ff4a74703549d0c0c703c54e7e31685c2a73b01bc036939b8b2217ca9ccc017004608929cbc7eb10014e5647a88e910f223949c9852911e14e4e260938b2246445a9c5c13526214e063629380a70b431400e917ea6f70ae48b046ed8dda08e2103c6650cd2081a946c355069549260f4922f858e08e2872c4ef02913fbe1fb80c104713f5e25492490fb13f5606e8fd3819a078a7c5c3b108811f368a4917e8e2f10ec31a87ff0f99003e19b82791f1605dc001800f0e2d3e2e3a287430ed61c541318005012d3e0e0548f8186ae1b227a2c53302f53cee0db82c906e11c5e15b87169e5b018c0da87229e4f03cc0ce80a89de30efc335476d857e08f221ac11b02b90b9e044861503de0b9c11c84350ebd0b9e17382650eda10d63d1863485cf0b9c21a86349dd70fbc02c85c094874b5c34c47f990521fe24a0c66f0efe1e2437c884f0b3e1a4a463c8c71282283409a8b0c928304b409b8a78918f290c56e812f188d21d643a8893026e220245bc941116e04d44634941825e04b449948f99dd623e410789409dd7085c10888e49cf73d147a385011e5139de036824100520382726c5371b971fcc0ca49f18d1a1b524e8c6e921c926f6294878e935f161c2d549a18c8a191c9c3498f837a4caa485c591121511863148095107e1f44230498586ba18bc05382ae92e7006c917496d897e42aa482c67311ed034e068802922fe05ac0698091011e18fc4b9890513e227dc1198963a022408c30a902c92bb1a2c37386a692a720f488e8314929f4a3403c4205840a262a465c555117d0816465820502d61ba429590c29277153c0979390840b0814500490b8c1616ea470c6850b1242aa46dc3610dad23464a7813711c1232e1028a0102d61b9c06980d11196154c34486d50d4e183431f48cb82d625cc6e580d3019e158445888bf82aa3eda44bc02922fd0cfe188866a84fb4cb42b5420592e6372c0b58923040a0cfc46f89d30cda0344045808f005202342a2817506161acc7eb8ef11f0a09f435d8799067a0c748bf8fd0911b20dc443c7e709c121de2a692c0867f075c4f042059246081419f8877110d220e21b908290ef19b4359888311a221dc29f90b7108a20ac31188da910719b4359808b011a0d6c0d48123112e14fc44686bb10561e2442290b7235a220a446c09101161874314888d07be11e244bc66d113e24ec4a990b6910f0cfc44385470a7e26ba443c5630d66225c28d8886912f225c31189bc910f19b43598091011625744038571094e4234422882b0c3a18a423b888c904718a4446433f8ac622fc1ad8886840b248c33686b30a9608144b68855224e258c141c175238d081649182830cda152c359890b0c4e2154893818f0ac608144e888cb238d0816359862710aa208c18580d3019e09842c38205067e18641b081750c66263c4bfc5610db5242e340854b0cda1acc48589679056211428a913292170244045861d0c52188c44689eb137a0fa423c4283924605ac2a5851b12ba1f9c269818f0d66022c0138019121604dc0a584e30c8a44cc76882831089242e28d854b0cda1acc4b9908d108a242c415495d8cda1acc426885b211a25b24a9c8450f0246b24a3c3170f12213c899491f8c42247a4a2c08b011e0abc154862d26f524de29284ee926316b4496c8110f09245e182812d062d243e1828316910f1acc336896d125a259c44391ad0f121aec29f8962886b1ffc3914433886610d48b848f7a1b646aa476c8450f0246aa46cc5870b5905ae0b5832e9197251c46d48978cda225c4ae89b3236242da446c623134105ae373816b06b6075c446894b06b6075c1cc86e70cea022c04686730d9206a430e812311962364487891712361acc8d6853f21b5236600c8029270a18b411248cb8c3a0c143398019005209d410f83170f12274c35888cb0d75235e21b861691970244047853f130a23dc1078eeb13b614bc1308fee914f022c0138019011a229a461c51d1177130c271488d92a624b44b38673060e221c18b87891119229e0a481a8911b1acc33a86c912c618749c548878116023441ac123035105ae068802922fe1b9c6e5816b118622ec41a8887025a24b241ac0c50dce033c4658883111a21ec44f8175114e20d429381dc914f21ec0628019218a00a40468f831cbe08cc1258253114e3e047c58609044920d60628019218a1b9c069802b011a235c41a8fd50a020e2c7e983fb10b2) (ReplayFast.packedGroup 6 0x435a431c0eb10c54a4e07e9292a1030104840538b8a8e4e2a9c2c2cd2709230e2a088c29e8b06c47a2446f81ee11ba92cc0e924b14d5e1679356a71f13049c7527b81d249ea131c2c104c5217e161885ea7af07fc121532f88fe4cba9eac1c5030d4f4e16890c0a68b187c9a253d185b64cd2988c547262149ae0df926a9083039442050fd86a643f285bc66d216d4eae0e293aa85270b541494fa98dbe3ea248fc629123d44ae36f912aa14f0b4c85353cf8b9e1bb29e6c085010e4b1a961c6bf278d27d64fa92c312914b3e25282d701c14b0e33992c30d5e1874490883f0106021c3b98289041e240a961c6af0c3a18b44f492cf25854f2e3318348a793085c14446ff8dfe42529e3c5250b014f160fa917ea78704d49c853c189de198435253bf8bfa08443139312a77b0b34122476184ba4c4c4068760827b137409e53bb805a006c11253b983ea090a9dbc0eb0dd94ed624f82d70c7d1bb645286ec8edb07bc3b653b38dc21b62580c5411601410683490770c2a41029d8d3b11ae2189468f53b18c42187c68c4b018a9e153458053af81f60bfa9d6c34f051a4402891c03722454eae08f914aa75307a41628236a54303c495051418a8a45029d0c59900654cbe1d1844b087144460fe9110a24703949978074a01b40341279122a32706ec079919295bb01242d483ce95934e8456e8abd04262b2256ec20f04222b729d0caa9156a085c555539f9eb2395c8548f42a73312041d08457008603a42898517079a4b8c254539783ba27440ed53958c4a16aa9c9c305215548be2e7922e8ea7036406b863e84371c4c3a9821aa65b067405552ad8a82130c2704fe983d23fa2952d16304714a569968570868315cc2b0429386820a4a8c2c21f0b8145c6268866aa263069c364512384963fda882c5bb2187199427a50bba52a455c14c90baa10309fc04d507f8b2216ea83ec84b0d3141ee1309084a0f31e2418d504f8cfe44ca826c695208b44fc18b503583de4582819c92d0b6140be15f91849fd309249bd4fa98d121a927bbd36b121d22ee2a088ba9d83191c18b4ebd908a1e044874ea78b0e187c2d64e9b8b2216f248ec91d1d3539d6162875c8beb1e0418d45f18bea197c2f84e6f8c5e029c23d49ed8716078a47ac3a9087123c642288e98f020c5245bc2132355229600980052559053e06a814f27412286344910490d700f403b8569879e054e3da8704829f22b44528529029e054c30689ed120108c645088f082a722940a786a302a601b40358021002e3e640b181491e9d054e03680691d25053e37388a50ad2129c33a806f00da01ac0348021002e14a42148ec10d3a05240a9823110d622dc12d814f1f4122de036806b116e0e647cb48b780da058c1cc8f4c90d701b40348021002e05240118e9b1ca222dc1ad83990d923a4412b8e830b720892118c8a50a521b9c2b48ec102a61a7433a823110d609440a9824d00d2005c01183991d0a087c112862d21cd21ae0358069029e39d2118c06b04a6093c0a783991f51054e47a88e91cde23c20a7c021002e0524037806902a6053c7bb81631d79054e03680691ea6058c74d414fa74e008400b814900d2008c0a7939d044a054c747824907323a9a0a9c16304963d2a0a7c481274e008400b814900d2017c7f4815502a6053c435895912d604d4118822f07ea3974076807322e13b0634486a69ce308944b4c62d0d9122962b484a700de01a4216860f120239c44b488a500da005c0118ec1044a40bc7f5839904aa4062817c24b049e0e647fc4e7186523b024b4c8a501aa031c8d086890dbe1a940f1806b00d239c49d3806d00d23a640358e71002e008c30782251d1a092475283891d6e0c74494821312d1405e26084e092cb183421648a5a74615a4253806f00d22294216869b1d81229637386a5114a259280ac5011f19403e1d092a4a01b3f9c12a9014a003491c18a49ed92de08cc4f64fe9925208cc4a14fc78492092c7524f9f925a0c52761c24f02d23d02739ce6702ca39524eac88110f201b400b8023044a228c1098fea937301b403580691372398c0b48f2a937301b4034816702ca39424b2c06f00da01ac00b80230c1e08944b288791102228c1098f8d0a023f9a4b2c01700460894036806b0a2e259447a893d13aa05541098f8c914b183445248a1937208cc4ac45698ad2036406a85608ad315a4036806b002e008c73988a11f8e40d49d38253049641fc807860f0449228645093a29d771ed41e648a180da01ac4508f9f0ad21b9c45289d78d1623e630686a4914b221428b896513ae08cc47a488590f223e444248a18ad239cc037806d0a02059c8178ebb0dce228443c88850a1e08cc449914711493aee037850120f215a4739890100da01bc81780d7049e4a0c8264e7380de01ac0348ec31ce6140475d4ec181aa031c0f186e721853ae60f1835b03b93a5e7588fb702c63daa737c8e5136b151c9c949b1936241ec2e4907c9363172c2e79080923b092475349118f020c5a484d397222d23e611988a48ad34004351850d0a5239bc208856911ea23c42a3939490fb035c06382fe8ad31b7c34480d901aa0ca42b483730ac21b6243ac43708b9201645b88748ad339bc1948021002e0524402897d0ad224cc4d8887d23561e1c403856e90fb0824107821312224e7c4da48058dbe)))) (q (q (ReplayFast.packedGroup 6 0x33421e849308f6014c7c180a90d8204fc0d090df26ca1b2c89054e79aae1ac429f85150ce6539aa7bc67f28e1539e6b88c112882189c8d848cb87d213d431594350cce16541df94f5088e044406e849329ee061a1c6cd69071a111468283bd077e0ec427a84ef02461434465861d27f74fec320864d128d232e2e088cb0b750e3631583e9071a111c1de83bf09ea13bc2e085bb02461434465c2090bf250421c6c3e90c56124c23d843d019a50d433c8091071a13d4277812300a61434a738f83015204fc0d0936500650e361f4862b092611ec06f80cd281235a4a1a86790122199433485c10b7601547c1908b0d82440c1a4929f071a232a474d0a5108a194447455078c8e3e7aa82c05301515046a088698a603085c9804d058a9214fc682550384260c6aa80c6730e9a1d4488e86bb0c9a0c5aa7fc92d26252ce610b8213167153f65ff9497194953eea7d85430a7e344aa7dcd490a923422a7cc21704262d0261dcc3b0a863142a7bc09128b200cc1d8847b034213d2a7ac34f06960b541374adba9ea2b6c2a28c50a9eb14fc2a58ad8a7f719b49fd54f3860a251a674c66d2581338e6708ce30a8633a2670c53f0a923382964c66d25913b06336883d223a13bc27a850d02463b04a3854f1a21244caa72d11d101e0c64a7285aea9df0844a3654eda1461a4aa75c123121d53a6601820f17354feea38883d0c8e4feaa73c65f0cf64bc4899820928212e661078b98a95b52b49a254e58786048c27a4d0b9a1615242a58b02a9c715445594d0b9a16154458f54e1a9c230ec2a88adaa9c315242a58ad4a813502413754df8f1a21141908695045617e42f846fd8dfa1a529a3c61f268e26ba9dfc811277d53764d78887910e204a599c21704262ccaa6dc13509c550262ca9408a91f02442188845109e1fd43d792b7070205cca4754cd8f125332a6cc3cb25fd535e311885aa9ab05cc12f834ea9a7130c97f52e1860a20e497054d187964be2a67c211214953363238314a99715042a38c509a0315042a685471a01532609a9426a98f007c86254c5805a09baa61c0f30151530632b86590bd952fe2838edea70b083c5c340fb81f64e12a5ec25f257552ee1b993caa973207c3e154b78ca60c62a5ac20f171149561829254a967151c57754b1860a1a1437c4b3784262cdaa57c5151a5952b6496831aa957199c88054a98f5e470a9ffd3ff2621508e2609423121d4bfe33892fea94319c4a50885aa94f085ca35d46b2119529610b88f1860a23c489954a3a26621144068781268a137c18d54a18fce4f0aa4fcfcb278552760b98192a93705543f4873b02d9526634486d4a8e719f4a3940b180aa02c2a4bc217292b0c1418a4ef1877a3bc283cd0790d75524e1a9930e97cb187c5f24bb58c4618845da5491812a117aa47c36122414c0698086baa91b1e2418c4be7a91a189c3128be6a91b302c3148d1697cb188c3108be4a917216c3e9845ea913146ca43c137284d521602a80aaa90724b418c548185be0aaaa13c9a1284d51fe28d86af0ce24b02a3ec90f227f44fc349547b84120c52a3cc213262551de33190fca8eb124c22054738bf61a52a38c673258151be212805108594f2e9e586d8a8db1abc2c3861f21bb43742d6546b860a23c2a34c463092613bc2668446a8cf21143fa9082a8cb14546a254638aaa1ac413e5461a82244caa2fc55504f95176223849308f5516e01784469197355c55188cb197951661f592dca8af0d6498752eb8a1a4baaa2ac66d0cde319aa29c36325ad514636f93e4a89f19b4339894ca89b19fc4b352ed8fea4bb2a25c02f003e0522a24c1a9288f048c18b544586c20c82a21c305063151068468cbca87f12dc070543d826a0c5aa1ac025286950ee33a86e50d9150e616f8384a3a347448994697826a1a5a95dc61f257550de1998dd4a86b03642235433877e111aa18c6e30da9507635785890cfa20e4a0e53758d6619cc9ba542f8fce204aa16c68d0bed50ae1829247121d50a61f0890aa84f44cc9f1c8450f021f849f154258ca6138a9c3c50d270d508e7e484e2a84308241e185c0a83f23c434c53eb86e64faaa0ec8450d29506e415883d108a44747608694a0ff182483f54198aaa26d2a0bc68b0bd9505688e831aa8271dfc18a54118bea2112894c4c3256e44a4270540f81de1c6a916c60124594bbe26092ee9003449c400540d803e0892a05c6570d914fae37193eaa61f19d498752c781b6078a89bd2c7226e46aaa04c1f70b81501e25a94058a561602977c13725dd500e1f085c0a5df19fc977540187c611ea75ecebd21194ffe3f48789121d4116822908ca5af4b5c84653fd965a04dc69f53fba23a0c5a9fcc66d0ce2313a9fbc1b901c14fd609a813714154fce16582fea7e3211434953ef9f920c6a979c66f25e54fa620e93e8a7db07f41698272a7d71b6c36c868d27694fa620285f0a7cf101c2fb8610a7cb1a2436c41e183720782979c6af0c3e4bca9f1c4e30ca60c5a9f0c8470e994bce2c392f2a7bf46c434c4c278d661abc61353dd8d5e4b029edcc650c3e31aa726c5451c993f5e0768fd68e2f122c38b400f8576003a230c55108c1290e2908a42a563121c9585173835e45ca09ec04702794e063619380a6b301949ac4733858a1cca7e1c4a31f851d5e1288756a7b3121487850d781da) (ReplayFast.packedGroup 6 0xd5c3328669099a4bc488081a118fd30f63148c3caa57152429f8c38aa530d2c1a6808f19c1549e28b8a36aa4b154ca3b5045aa1219cc8229134a9570234047834ca59b129486550df8a2e2a2a822c653060a53a21c6c3e507193f4e06280cf03c53b061ab8ce1006633ae0c094f499c30c3418780328c13023404581a8871b4f041c686091d811b361a6834b011e198c822438d871a0d5c96681cb06e63f4c2b04609871a0d5ca2086cd259a10f21c6c6090cee0e3427a8123027e0504a5595250d125144a4c95232a3e0d841bc90df0cd60c0c95c878319c233ac89ac67322691e0e3c18316aa4b52ac1c68ec18c124ae47605477a8ee548a760c4f5024613bc2868ec10ce60c5ca928789223a1904427883d29f64234a2e4ec18ce61934329830528ba3b04a7455258ce60c5c4a3911d29f6542441e54ab871a10f631584f5028213bc1ab843c871b0e349e0c6df27814b5e42a9127238d0e361ab88cb06f60de41c686612a46199425f86090ce64b5ca7494fb0ce64ae4a84883d223a0c1418a82090b8216fc35f860b0daa3f4c31f52d78cc2548c1c6860925ae1454a5552d786ae232c1b0851525ad54860d480f303c552ae95c867319c232043408ceb25814b5e96b94aa919719a433088caaa131ac43578d58a9d332946458cbf29bf15548584ceb8d621abc67554aba5725174a7b86b10d5e3282965c84f259551762a4853f19050e363309523099a19a4332860906ae18aca2092f10b761b7c8808c7f03420e3427b4c7fa8ba11e21c6c357220205cc2fc82090c5619cc286841d08e611ec1c691d90d5e0d241b08c7f2a2e330418283150f121aeca0fc53f1ab531fe34c88450f021fd4a4a941f238e31faa0fca4314a54c2e165826ea29f0714a2346098c12453c27a8123257219cc6b486af195a0c1418b878926161aea86fc5930b22437c31f48cba83e1b72304d14f0cca12fc46592b91ada35a4656930b0c11519e36f86a88c130c1435786730d7623843c48315041216fc30494e8a617519c6a3514f9196510436f8d6ca08b1b8c1b99121069a338e16b86d69197338c277850d11964ae48224ce399c60d5c33984bf22324ae4966836103961b4c2b084a1229e143427b81232a4a1abc65683050d020c5c3bf87890f021be442794df0b124254547514fa572453ca9052cd8cd219841a4834b038a158406f84a528121afc36b514f8d5e19cc1b08373295632b288cc6690cca0d5c315944125e21b348808349038a502406f856099c7232c95c8ce309de1434822d5210d5e13d409184ef0a1a54248a790451069350e1a491190cd5338e46592b90ce61984a918d4309ee048ca9286af195a0c1434083170f121e0442786bb0f4e4c2c67186bf259a1b62a92ca910a3254826a1c665097e232c95c86730a1a54843578cad229e1a0489992c1108a1e0441c83150b1208242df860b1a86150c686541f86920b5ca0f55238dc60dcc36c55218ce6343c6a28cab0d62150c99f54ab8d024b5c67192c0a83f19a433086d906921afca04514f8ce6191c18288352581232e1ab862b283e13bc27a9459087b10f48878479083a0684a55443d8c56232c21e92f1229e111aa0fc62b06ae199433492f10b764404a0f910f08f2068420e84f6a83f19a41ab862b0cca4bc488085bb0bf208242668447092611ec0d084f70a1a507c1828cacaa3f19dc18685950cd54f06294860f2781547630785bea5db15549769082aa371abca7b52b9a57218843118be8aa33355c3118bfcaa2f35ec3118c14aa2b5454310862317d5545660986291a41544e95c86211a0d54463118bceaa1f143427b53eb897e194c9f544e98cc213a43525501841e0c52a73c173213551eea3d85bea95716eca5585c2a9a7188c603548f897e13baa33c5431a214c2e89986950a1a17e4985544781b6072c89054298c5650a2a20c6770c563e02a0ad4670d29259e3408966a7d7511c27a48359936150c642477183f6087a1dfd4150ee10e361df838d1ad24fac69d43198ce620f441f911d0ee60c64144809310694fae2a393650ce635c46088d57042e1ac441e911d292a32f21dfc3bf07620f8422251b5982632fc5d5907f841e5252693c68128e1347e35894d28d3f20ac3d38384877f0e341df8d691a4e1a7c95c8c11236a2cac68f80952a020662693c62b20fe34ec2a38b2b291235ea1dfc38d1ad20efc22192b9093e52646934cb78cfa1a0465b43bf9ad20d5c31594e71a7641fc6bd8d570a364fac22383bf0b7617042fc8209283e0c1465e53eba7d633cc60880df197a5104422948f0f020a04a4a54e78c5641fc6b48d279a4e19cc69d8d7b1aae146c35892c1107a191c33e911d108e0c546bb8699297708242c894358bf216fa693c5470a7e349a95ccd1f0c52304234fc54b0a922c121c6c38d0d3e35a46ab93650ce610c429f950c9a0b1e043f6469f8d3e0fa41d884448d3f10c46b4869f1a0a355c3398d1f182218a4a86507fa0fe4ae234fc69f09de14a46bd4f838fde1fda34fc62b286a19e40488665099a17042dd8447019a124c23d80550152422c7c183572206068427b869f1af5526636f9498a5731b7c34493e50daa0de495c438d9ad20e34a7353eb86a64fac37194baaa1b1ac4a85c85b0ff6420aa84c4f509de048c28693faa6cb35c43138c10887b13d433c809101be)) (q (ReplayFast.packedGroup 6 0x22fca9081e30eee05240d180cd003e0f8c2238474a9bb311c621866f0a7e517a4b3c35712ce53d27c1cf830a11535e24e8560a993127c7788446a87f12bca1f42ad80de0ab24a9c21712a552f61078ba0a2530c542fc893098a704d42c747e5886e0f2c95691290fca05cc41494bd069d2d2e6298bb929de2d2aa5dd11d20fd519e3449466a96b0f2ca04549f813a2f9e1ab8be6a8f70c14263920897cf1b7c33a86310d912f965f28be6a88f53d41a7802d288d51b61dd83faa88f00c42688202a86b19bca36539da85e16c295ec3cb29b93f2e09a8fcaa36b0b6c3e650b18c1e3ea2844c6af29ad411633f92bc9a8b037c16b897e9a6312942b0497f8dc625fa484c11b23bd159e48485669a4b1a3436b4d1d9f06420a687c49d088532de2498442990f449c29b409d813a321c1ab9118990f02743078bde9897154c61ec36128a12f7e19488a0976b02b44f9c057035127962638555222d230e09a8fcb1185278e29f8d2892cf0074016951e91c300b401884d0910704d4a4f46cd989630643578966871b423c1c644fd86e61b3222dc49d08810e3669d9421192d0856357882a813b02741c68cf9042a4fe45da84fd18b60e3422d8c4289fb0e3410a84fd189e02746208c6127f2130ca6f8c6c89fb027410a838d27f213f4465838d19f2220c47088cb176a146c4aad33f184523865da8c37086e542a441cbb511960e3467c8c4b0a36155e99f8c2089fb0e3467c8c45176a116e46592d0878b04d44614215813a25546ad95092a2a19cc1c68cf910b61f4c5ef84c3078a155c10a84fd086e42c42b2845b09ba41122c7c305226913f63399515107a44745f58c8b060a54045c14215871a33e4a848bdf078a155c26186732a2a20f488e885b0ff6063c19a8d1313ca278c60490b1195e52541828215041644d427e858e8aaf143c6b543c597be130c1c68cf90ce65424a8a885b0ff61f9c68f84e3024604ac09c8c87196e0f144418bea878b19cca84951510b61fec26183c31a1e20f488e8357031e0cd469288e11a3a426c1e290b102e602142a98557187a05dc331874113e6182c9ce890b0d7e1b5436c81a90c7618f41bd92b293e727cca9e4d1d9a3a1644305947a9a4b130ca744d0f86060c1461e94e7191532de26186732a2a0e3467c9509107a447442d87fb031e0cd468989e513c630246a283c5216205cc0d88c3d02ee0c0c18a94470e81321e1c68cf90ce65424a8a883d223a46d25efc38d19f25424339951510b61fec6988d3d110633fa4aac09d12aa2f7a5f1c1eb0de21da48e24bdf871a33e4a898bdf17c6146ca8d95130ce632845fd830525961e2418a820f17252f8e1c68d2897bf343c1c68d250ce64b425e1c51f2991255604e895517bd1bae37587b3079d25565f1851b09861ac4339838d19f20d5c643885b107a349c68f87e70ff6447442383c309c6048c095813912aa2f0c0b99533187a0c0c34c943506292f0e28d84c3213644cc34c9089297632da4abc5910b7d25561e1851b06ae16745e1895502e654cc84494350d3125564aa89570a364adc1d183cf0f661bac1059088990f1ac46434c3d86ae30f25f1cbe30d6219cc1c68cf925a319fc9684d018aa61b6264ac12301592f7e358838d19f22f7c6809525192a10dc339950c992b2f7c3398bf1192a0c1441e911d296a0c52a92c38d19f9163e35890b1105e426c0d8858f1a93041c6a44d01871a34ba67ccd0119f114d629a95250a7554b621b952d213554fe3e887e4aa7b1bc41059494a86b0824a1a544784161bc2a10c6af1a4d321e30e8c870d025082974c68125d1321e64386290c422f32a10c4c30ce60c1489988450f021f8441c8315255a160ca104c87990e188c5e152e9a5d24ab26a4c1770deb1d0c37a4bdf97be18a43108bf097bf33ec3118bde987b53d400e80ac976b2ed461e8bbc9a8b344ca238d49213635aa056c1a901e602b2687c6b10d5e351267cccf90a9214fc67b4cf999f2150c6924647a5961e2418a864d0c8e4b025f1cd0f0c42188c5f14d0f9a1e18a4602553b9a76188c5f95537860a1a0419055338cce1654a7a551f829254caa23cd49098634c2a20c0cf288d02761f0809ca813130497f5185a38e34a2894c5412251450e67083489d8354dc7605101811a00a4a7a493f81fe450a04ed4410c560e34371893f18fe440404e80d503c54406a20862b06ae31fc880808b0146198c3659185069144063158c7f2202022c051951f1d814616a0480d704d63b02880c3570cca19a426885c10302440249fc031003e164c8c2493d927e24f4760438d87ca0e329e0c66d1055453e28a8c5a871b4f041c651198d120dcca91912b094a1584067914e985b110c21ec49d093e52621c6c43d071a44646168c6f071a19fca9588cb257233a2616c8cb257230b2a96c5352a4b05cca925119aa6a318428b8a4a985b30ec630867f19d1232e35886af18ad22fe06d837b224110f621e952d2a1e5104371832d0c560d5c1c684bf0cca133c88c952d0b76477c46584f70bf210741b08473086254ec616953d149622fc612553d8cfe1a4c42288430fea1fac84185091836055451f4c2d985a155462d4c2d8aaa30b45218a3eaa770e3462f553989de1afc984553781ae09baa9ac51518bd54c6a988b4eaa670d5ca9081bd069554c62ff8c68aa5f19b49ef552d8c56) (q (ReplayFast.packedGroup 6 0xc6633494dc813b0c6404e94ac871b1fe484d409d86320f8c04e838d1ae6145404e83e306320e346b98c0b1962318ca5e946a923319b49ee438d813a4d941c686af063244643f648a9860a2ee469347ed8cda51321c6c09d28be0c661f183190cd20c3418787ed115231746b58c051956085c1c689db13b251ac28684f112ce13ba454c7ed06320c3c18683030cd20e34454850d09e213bc0918141078624f460d89191236255249ec38d063219a4454850d09e2050427787ed061a0f5c49e48a993f222a41c685870c3e1fb418c86690cde27ec5e3948f17ed27ee9758cac93f30c643f688a9060630743408c510b0e1abc3379133108a131c41c48a987c635b43f6c319061e0c3433483e30fda0e345dd850d09e213bc0a089f90a420f5c45488ab19c127e64fd89f912a92eee3f68bbd1776308429f8ca1294e2fea610c3190fda2ef45dd8303013a4d9433792cb0f120c5410b937d29492eee5de87ed07c6304c18c94a3071a19a4a848d590a7e2eea5dec7ed177a189c1f18c6d184219bc4658c570a7e4cfa60dc21729064d125dcc50d29de13c24b3c14112ab0f5c01947ed871a1fb430f8955200214fc28a946492ab1fb44b3950d12a9259e5dc851512cd25563f683e3183614544aa4bff8c2e1fe429c47ed8b0e1abc18c83030cde0f8c9d08bd117fe1a1c2aa84c710721fb488b8a36a7430f8c337831906061abc2c3838d0cd24e8430f821729ca507c41e53a1984a1a1c62d8555098e20e43f6911714950c6618c93a11ad153be0919134a99f541c2d654cb8a322a4aa47c4c70d5e326ca3dc519145d4e862c386af0632532a2cbc59727412236340888ca48f0f0ca47455787b213d218cc3190a2a155c9238319013a51eaa52cd27179951ee29f86b126ca53daa32c6b129ed453e2c3861f299d155e18c8515248e0c64337914f177a189c29f86b10aad453e92389550631259e5d78555098e423442187eb12cd255630f853f0d62255283ed07d0b59306e8a78c1aa5d7085c3408305062a1e143c48811109e16bc9759132a48f31641c683192a32400692386b717fa19fc10b947b28ca161c80084bf0ca613d41e18f9f9f3e4d12a32c67f19425194a5250018cde4004651547b8cfe048c28a9460a48f19fc923937d0a2a51c2923c51518352eee3378217107a203c88e831b062a048c32894ef09e91b3610b8305248d193e1e184f6863354f41f195330c9e05cc18c464f8a7e1ac4a51866f0c9e131c366464fa946193c5dd431987c654f4a99853f0d62528c3378357069e097c18c85872a82085ca3d8bd08633528c6098319197d5506a99853f0d620f8ca51866f107a4474aa0949517a15506337883d223a4b8246cc61f11b1411628a9044aa7b0f8c6ad54cf8c02533aa99c3e318dd528e313861f18250e361c694a3295b02746af54a3a9460e3404e8d350a8e52b460586af0cda54caa56d4a3013a0e3469a851b0a8e52b2a99d36525a152b66b8866d0d5e188c99f94f7183d528e1c6809d28bf0f8c6ba53dfa37612a260dc6270cde306c10b86469837232c99f8c1aa5c331bca4b8cc0a5af3104a4b8c8aa0fb204483e49418c022d5a446c66f060a1be4446894110860c542d4869299371a049704bbbaa1219bc366858725ae3562366c83d10b6544c3fd91c719490e361c68d2f0d9a2eeca2f86af0c3e4f7c64d545f980a32ac10b851128d54f7e35b867f0cde161c8518217178e144426092e0a147528c26c84db2959326e33792d097770e3469786cd0a2231742c3861f0d5e2eec3378c1d19364cfa366c3e31ad90e3604e9365071a151c33786cd0a36428c323821726fa4b42851c38d0d9a146c2a3866f07c60274465931727bd255633789548d9b0e3428783e30d9a19bc2a39509107a4474a7e950928bd1b36a8485470cde316c287945e871b0f8c69f809d26ca278c337838d0d99236634990a311b15356a6a909aaa4b19bc856551f83a603827c1c4c71f05532ea658c069f073e0c29b5129a2523ea21f1c3e3013a547c6af4d05862e3414284551f87c6547c6b45001860a4002a8fc3e32a3d33ae1ab802d19d5547ea8f8c06aa43351c2a08d2eaa3f161c35794cb8cde32b46a38c5f042e0c1426392478d0e491ca4a4b8f96f6150c5c752558dbe4f94a6f8560993719bca658541042e326ca4a868724a92f7e2fc8bdeaa371a1c1829246a3fb02448fe543d860a50f2a8ac83d223a2ff4a4b8ca28633085c1828318aa270c14343882eaa1b14fc62c550b8a3a04d441e91350fc650927d3c1631f4d4d969b286230c3e3032a77c3c30b5d53a62c38618a23314fc6a743bf842e0efc144492d842624b21f1c35722320f8a4f1c54713c5539e1088a18a9bb51641ec8ce0a93f4fac41c492da92a24b446c537d8d621abc5fd5185842e2d2e7cf88d8949f1ac43578d4c8fdf20fc2c3937c87c71fbca4f86df0cea3e04a33852907c628b635886af1aad0f8e339861d013a0f8c0b98b4b0a8e216c41e87e70ff644748e3938b150a293ca4a821714592d2e4f1867310b61fec8c243e386ae3f4c1f148bf8f021cda3f7cc6b117e1b7c33a809d1f02187435794670a1a14a4a6e85470ce205cc19488a10bf22d2c26187eea9bf1b7c89584a527c91fbe2aa91c70fee1fec3f79089175e259e88b8a26917f527c1ab8fd328ce14a41f1c967061e) (ReplayFast.packedGroup 6 0x170285dc6c321754a6e053929a977b187c5de533f8c3e53a24d7c61f135d4bc631592f0a103039c84052d78dbe4b5a2dec62d0b794c063399454a5db19cc9c94433811210ca2adc0630ab50dbe164836ea30f018c8c3528781ee4a1a761c24b1d8546262e79189245d4bae17b82f501c14b862a1883c9f974f0c1838fcaa5af1a2436a82dd27c94b1e346863d0dad4b0607f91a8a283450492cd11f235948ce36b82d709720d3408e8186a41304b44a351fd85a24d42891c37706ea0382880cd7b0c42348a757cf691d5e058c7da50a38116024423c509b891214cc47a4d1f8cc2198c0904c3baa5630ea1eec59307ba16ea007c0e7001d227e2a08d1e911f223c2a1889e8bcf179c33550898c4241ce2a487ec8b7b165410e85bca0d7032c963505d8372452a829c033030254a2143c261050d40fea938c08a06714fc976500387ba133427a5001811a023c1a74ec181223b027f0c26106753f0602192589f7b070c8a54f71805a3f82760c3b100653ade30a82649ad70ef422043c18cd2199c1e04d678ce64fe26acc2d9048105f60be81bb0241286e19b8a1a9a87131c2608d2a98b7316c7b84d21807201da62bcc571d0e4e947f24ceb841e46aa671c11b0cd532fe823900304ee40fa643c66d2839315e6438c5699630b6c12042e7858e0b9a650d06b20ce409c829905d1d5e41cc7ee82c70b9e06bc86b4c8784aa09247494c6d9d664124127902a98c7422c019813f09e13176053847698b73ef40b18eb698af404c9d28ea098a3016c0a44113822604543354a7794ee404c1298ea0983b0c1c1828c7497d72e7c1198d66977319fc34a4a7784a2096c74948778cda144443b49538a22254a135c9d904d527ee16886d693b7128421646a98a221aa24a9c51914ed249669f8513154d09ae144892504d5249e3008b3e924b143404e8c1b0b5d246e2888519145516be28885ae8d53146453e45af8a3229fa18cc4c30a82246a135c2890a1a1aa42d78925124e315c13583190cd213ba354d36505121aa46bd809d0a1a307435784b51a7e0274370850d0cde0d5c2c0855313b615740ea8c51098e1504a92853702e627ec1818953177127ee1a594f513f60d3a354c2890a1a027437086890d5109ae5f5826a98af2fd42898a3698a334ac2898a8a984340cc18a4be7885a51bc862428997ce0a2433c809d06ae1b843648c1b0c61307604e8c1b87be12d43c784f7099a1b842c081a31827436423a43e384be0f8a602c27f22452ff633084ee93f7008c99543e38862186a135c09d0dc20d5c880896706920f8c13582d70dae1984277945907b23b021f1c9fb07c52fae1bd8379013a0d5c88083e3004653d40cd930c87c71b841f185810aba4b521e0c3c119c12f9e144852501392ef62c386169777127c8fe49fb804609ba4ecc1d7013923c60aa8fb485134d94144866f0cfe28b44788bbd13f627645dd8d56977b2efc5fe8bbb8a8251c24fdca2d0cde276410b90a328e127665168c590a824b02478c67f17e6313410b88f1192d1f96694854319f90a2614489fb06061f9249ed23326651f96a51866f2a122ee44ec87e51826356465f854126011f96a518bb913b254242c387e5098e24f23f2c4c10fc92766a848bf51a7a326469584c713b12ee6a84866f18b6313c6368c25098e15042c39208966f085c59b49fb813a075c04e86630dca14ac35449f9982a085c63749db86ae05fca20491b990e215247cc68b0dca14ac47c42898512246c5f3895592aa15042a18cfe92ab34ac2a68d0892370a2448d8d5b0a8234fa48dc09d19d60d5c88086750d12511c48d8357013a1b8433a868912aa0dcc2d749d98b0e1b324b3c35706f605fc1a546cd8cde1b324b2cfad0d463f0249ec66f1af630549708cc10b0e546a3f2c66f194a546ca7e45af813a12c6295946685130a241ab84b117ce16bc5fa8c130fca2faa2d7c4b105122f9c26386b117ca19bc1ab893d0b0e16bc35d883d0f1225943f292d692cb131c3589513193124f669e94d91a4116be258828917ce0d5c62787e5188112c61448be517ce542469594b51a110a2604e8965051224f426381d70d125424a51867b0cde12c46098bd10b0e4e4a258c66f0d125424a5186bb0f122154893893d013a1b841ab9101042e16bc0b9817f0a6e14ec2a9843112ce0f0c4ec84b1292e25d24ecc37906920b5c36d49678cde20fc40892ff268a34f22d7c6892a12528c1ab834b06c2259a144c96513b21ac44ed94a305122fd4a508a3685131ac4a51866f10aa449c41f87731022131c04e86e119d60d5c8808217051205cc29b853b0aa610c436c83790b5e1b0c25a819d08ed16be0bf891b0cd6160c2d783c313fa12c2144c09d0dc20d5c880834b29ea0d3c0ea944706f20dec011825f26561b0c1f182890aba024c36a849f08ed276e1ab809d0cea4d94a2384c702e61ac4370866f10aa449c29b8553280d27664b295191aae1abc337951492cb25943448c6e92cb31646378bbf06ae02743708675220233aca23891b12aa0de4335817f02e64d94337896518d6313484484c71a3e1fec29d83c3086212c24b2c023004a01a403789650b35259e33783b519e9259629584b512c925566a186d6927b1a246ad491b82fe1b841ab866109a200941d983bd096212e61bc8ce3069112c61f1819d08e90f8e25c84b101c1))))) (q (q (q (ReplayFast.packedGroup 6 0x42141c0825f290151962a79134a8bf1abc2c392eca8b319e485a545584223a9aa26c3bd088d511e1b9839c91b718cc46d5441842e23a297cd2f927e147f610988e8a03703e40ee4fed87d213ba747c4a523f924767f6891d1d1d3fb67f6824f04963fea7f6cfed04aa406a736c06100c6019c736541f81d6096c4f6541d806200a4011801d06ae450a885c67f0aaa442a5d8cbd31762084c59852e98a364ba29ffc05b09dd170e31585c2a7f3023c16b92c0a7cb0b1411d53cf891e4f3a9eec399243515a601e83a308a215a49dbc0e500f14c1e31f84a50db14bfe16b8272a5fb4bf48039049049240aa97ed2fd04ae093480952fd9fea09447f252798dc6448c36c525d81fe16028f7c6710a9e20aa8c8c6e50a4e1a928c5c3a103de4486247918884372e9c10d8bac983f2e945a8821716812f26107821118cd2e9e8908ba717452ebe5d78c1f041e2f225d7c21304222eba5d3c5fb174d44862ff86011add086e6ba85fd1af10106020827f0436420244bc89701c1445e12d807ca15700dc04b50618226050a7cdc02d23bd360602d81429a0346441754c9b84a6172c3764c3d8752121c1fb4c098a4a13c25ebcbbf235a2f5a0c2c1c5030907260e4816097db021c0428eee93fb021c15b827722b927b615b82f093bb1eec38c49cf83fa0b4c8bf49cd81f2078a4e5c49b076e0fea410c5c924921d7c41086049363096472849ab8762116a4cdc06300ca0c924b5c2db0489244609a891092bf147c2a78ce891d323a432194ce91d323a434a4947826e153ca1349438aaa4bf2497c6731935089e02e9229044d245623f84aa920f241c517851b1455242e5fa8c090a3a28da483c5210a3e2fb2479d08b09dd2396077848322b922ce02e8ec09137119c98348938dca14ac35248898aa630f41c147ef8cde1fba434c5cf0b924182432c2b9276d1df65d487278c422e02380c357069619741a6808f1f0218bc89046f584ce02722eac1b9011a03fc8c5450b8c5e0bea281c1a1030d132603091ee874f023c04582a911c50e4e07782ed09561f743be433d88962b7219dc3fb0062090a11ac08f05a603820f9c45124f107c608b93d4829f02ac00f8440827300e4393412b87260e1c3644127874213741e6405f846a017c093814f0dbe46842a986d901aa031c4f6412793ba25bc095812702aa142c459412b8a2a1752093c05f00d60cbc7da405f92de1a1c11a89dd01ae035402f850d0992053c36f85530ab2155436c8361025605540f888690a5224cc3388547098204e41be892f0e021acc185878d10721e4c3f09311202e04cc0978127074e0cf419d817903e61bd209cc23501aa031c09c41f18256055436f8235029e154c36c836113ba1554343830506461e343f0938b0a5226aa09cd52303c504ae36f8235029e154c36c836113ba15542ac850d0d0e017c44088650ce60c1429488930a8e13049d1952311121acc44d818f06b64c3c30e88cd025604e40f8831525fe187485583c30412160c2d2951d114507c635984c1060a19cc343877f0f0e1e2c3c886f90fce0c84281901703e205e41d386f4919b21b48d6489b9126220440293fe90db3f24988450b92de2774827884d100e142c97e889a899322b44b78687046a036406a8155274613244a6909510861e2c2b087018dc61b64a918361125e0c2c191456f86c23402265c0eb00f113264b7852d27461b8c0aa84c9099601b40358069065e241c734824b1f31132e0aa93dd0cf20d6c36484cb00d6005c011832f1f2616d411244cb80da01ac034832f120e39a47cc82531f7113264b783050a5a4e8c37181550a1a1a1c11a89dd212a1c044228843109a0d843c0878b0fd61ce440386d9064a154c88b84cb09924fac1ef816f0ad615bc076854928d621b4125925c90970f94316890a8ea71edc1e745d58a2e22ca18fc48f03d2462211ad3a301b203542b089fd13ba0c7c2ea82350ea60d6c33d9133109a201c2b5853f0a9623323a9c67b0d1a44cc426880710861e2c371875306c21b442b5867b0cae01bc35c853f0a921b244af89cd13360c14190862b0c5e26c44e789cb122a17e48c247538dc61b6c34687528bab14544ee423593ba175411a481b826e243a279d4eb09e51756285855512bd142e2aa81551135140e183833c846b1b8c3468553063e27744fe8515046a25ac182870106c21d4c36d423593ba15644fe8515063e19b41bf867b00d601a42819133108621343c587eb100e142c4b78305064a1c042e68233046a326c35986b71b02251c1b680390f3a1c1c03c80ed0ae1140e4ee85550a0601bc035806d1f36257c11988f2863f2774a0e89fd0aa61b8c28a867b2266212c421881b0f1617549fc89290d1a250c33d8325063e19441b086db0c6623942e845d58cf61a344a189290aa6141c9f285152266210c3c5884b103617541b08373125e0c2c19045d58dc61b6c31985d511cb17fc472541d925201bc036806b27f250747cd8155110150764ee89fd27f224a428a867b2266210c3c5941d0ca61414192541d8cf627f44ee8515125244cc42187eb222e22029fcc9290d1a250c9f2c23311c927f634489fca7bb035406381dca74b151c28d94f089cf153c27353a18f021acc18393eb0df14d7e74985cf1d51497601d935f24b94e4e20b84f4a64b4c9403c5371a6e21a4a9a2c62d2186) (ReplayFast.packedGroup 6 0x52e43025125a78a3b2287dc49d289940d604390349ca7394c76250ef84a209241278ee11d92392484284211db542167f192231c913f8e07782c7049e4f3a7bcc1bf1dbd3dd68478bac9d233b6c2e282b9129e4844240848509063b5c77184351dbd253e000800b129d10d62e281bf094201bc2f485d91d963b8415c8251024a18f490e80e11db603e47248e87086a3b62743c08908fe484221ac5d91dc203e472485e91d9609442e281bf1b3a1b4c76984351d8a3a1c18e8ed527ca45a49534e8b889210fa743c3af1d8a116c2f48ecb00de176477081251d1e3b3c15c84631db603bc3698ed303663b4c048806f1d1e3b3c2ec8ee10bd23b2c12883ff037e367421a875d0806392221ac15d086a04642ef475d9d8a4cf43ae4e8589023a1441687c723321f541fb90f1074211244d58ed49d0b0af424086389b3f05747624d9b9b8e3b1238dc00d057a03bc24080670e4a1c6c3ee87a3095a18dc2a483a90742366c6cf86212915207640e825b04ae3924741d2231d9120762e382bd090220741fb87c31ccb1ffc31c481d857a171c240881d105a18e240ec3a11daa004c00382bd01de399417682750b8e1c1c3ac881d00f208e43028e491d96167402890fb1d9209dc8888ecc9ccb171c15e84810eea1f1c31c4e53a53e3b1a6e3c1ab02c1334e3578cd294172824505851b1429239e1aa88e69217394c0b28e64920f241c4854a039406371c56281351579371e096812f176d280e5158a03026e289a669c6b10d66334a6dfd3431ee934de69b8f7908a23b6a69bc45708963b6264acddd1b7e14046ec4c6d87424c7a630c677244d31162968e1e973f128c9ab4b99834627825c3c6750cf214b2587ce471c6e173c6fd4adf80ba0fc2500c0e526e527de33a83331b5127ae33a943693c3014c0a549b380ae19dc33c89b293a7112c4d2861513931f5c3e4843a9383016c0a549b3876253724d2c44b1229267e33b8679003a48a24cec0ed1731252e33a8679133a252c2878515189d252e4ce8675129631124cec6770cea267462285111ac2084c5cf499d8cee19d433c850f0a2a34da4cacb870a222e924c5cdc728ee38ca4c4c4a307f5260e4c185c90b9638e24c1cdfd0b8e37c24a5c51118c1248e8dd84aa923f19d41998d88923b119c21f48f791de401c815824b1d6523be4778253049a3a1a477cfe504b23a4a473d0ef03860d22471ca0f161e04d456f48df94ee31b2461c5470a962ac2447ce8b111e39741278f52911f54941288e5090f724744478fe310f624744478fe31d0922c65a38b3316e1223e48e825704b20934748487b84a23a0a43bc05b021e0522438c3fd0b75208e33f88768fdb152435787ec8f53144428a89b28d3f130428884e2886704dca3242e38c560b8a1b2d08d224a4212174c3e5261224da171c3e9214504960929515111d04964a58a01019e03143d481db10f6048c304835706ba208c461866d0122022c0478871132a22c44e989a51316248c34f8131024a150c47b82e305d20ed413b827f04160d942198f0490f7274c4d288b10a8627dc50086210a324fea3d4c7a903ae21ec458812d11bd22d629292f690f72804347832f018a006486280270f52075c0a18e57116a0e1c1c789451eb2096c43d48b581223d940478f55011a3cf45ef8f5f066e260c4bd843713111ea63d4888fa6ee27aa3d4c0cf018a078c447894b116a07741ad808b011e18b4157839b28b2262c45889d313c21ea44e048b5819e0314a8d81e2911f208c4478a01019e03140ee81e3129622d44f048c38d621acc4c148b591620d6c00c808d0a4232549fd488f911e267c29f899c911f150c2a489c88f530c1c461469f870a1a7c3d48847111d1a7e336869e90f7006401381430116239c45a88ef10f6238c09680951da1223e84a888e9047208c48f8be8a6ef4ddc500552b8056009c26855278116023c35f86c105615496129825b1e9942d631790b4aa3b198c33385ecaa370dcc5ef4fe384a6096c12c8fe2aa2b18ac1f090a2a52b152c94a54fd9d9216a476a4bdf811e0234a834a01a9fa2f7c500550d811e02341aa834c97bf023c04685f911422f7c0b5950786a60d32a7ed4fd0bf2228450054fd86520dcc0b554f78a524c32188c031005e0c42a78c62b0b7553b631086af0ce6131c21b9513104e185a861c3e921864bc2a74c6af0c421544415492d8c3e24b28fed4ed135d2c3630091fc8b2b152c2a38b0c843b165410e92f0a8d318b41f480a71cde4a6ca348c7f083a0f72094c30902520c5a526c67729d128e61e589ae940f28e45268137140d53be2e28610a9d71894474536b81da03ac7064d379a6e084c5c652758d024daca4a4b9980ee49d43864b3996722e6460054e9853a0882328c651062934b670e93991c31311633b86791a5a2e141098c44a8e746c4a3954418c4e51028b2d1650b554a963e181e905724a92a72c1e9057208e23d9c7bd0f65537623483f0a90310ac216948129b311b47c454cf87fa101c71654bd8cee19d46338137164d52d6076916a953b292c10b8a9c865b19d41968e16a95b2c5409a8ae4a94b147c550548f82ba00b412048d182461b1433a86790c1223444e25483826a2a9aa40c0f701e210b2093c047024d51de28084ff1c692ffe31084370a862ffa82ad02b1f720c7482a546f837e06e4a3b438186c6)) (q (ReplayFast.packedGroup 6 0x53f221dc40b081e100476e8e491daa4d0c2b283a3007a21847eb87d704961f24764843b03ee18547665291890a123c2458edb1dae3b640488850a42f176c9b051c1890a0b2438f51a99d0a3b4a399c2cb0e65462e12784caa22b3e6c2538ed91a6e11fc25450c185a246a241dd0c11d9620ec8778ecea18300f41d0848f0b8a0fdc3e2870d2332019c28691c11d9e03ac12a80771d924cf48aa8ed3139e371ca5c8ecc907703ec724810100123674765883b04963b44764935307320a6e14f829b222920ee76585c51da243049a982cb04ea3b3441d918b0c2a3b5485c8ed89d6f0b0c75b51a7a77a3b2a7bcc2d10c7d181e9e98ed083ff021c13b915a801307fc76d800909063de21b7d16b1da901fe2008ed4801307fc76d8f9b001201fc76581ab0c0e06ec0dc81bd1c923b1476393291da60214162831d2422461c1278ed106de3b3c9e98ee29f3703b49ee4009a7ba002403f955d1d9500262e291a71dae01fc76592171dba3e6c0048ed508023b84129955b0002555a004cf9b00fe3b2c03281ab007a45acaab870304661cbc404808500123b1c0ac81c11d89485e8d38ed700fe3b2c0d5840b07fe3b8476a8253007a1324044954ea34f4f948d351c99c92108c20c8ee1242e3b520ffd3dd2aaa07fc8d34e75880e3b5a0ffc1ff1dc239d420e8f9a9ceb01fc7658e7523923b1c0e28edf09fe141c76e84051dad39d603f8ecb01b61cd48b18e75049e4b8c7674e7580fe3b2c18e81ab01b639d49d4915f01d63b247668ecf0e670a3494841ff80fe3b2c12981bb037206f47628ec71da60c74aac81ff0e664384002870900f555660dd8ec5037e3b7c28395591dad55761629554aab701fc7658253037e3b7c03e870726b23b4c0e384ff1d89555e7cd807f1d9601940d59159010a3b1c0e081c32aad080e1018272aab310147cd55578eba3b4aaaac1bd1da5553e4e58ed8aa9b03ac9eec0fb1c91286e15e82f083ff06ec0dc8ec522f63b1a03fc07f03fd0d462ee824083ff07fc7718e4906de286a0ffc0db22fe07d40fe8ecd03fe553406481b9037a3b1c1a88ed31da20cdc9ee954eaaa703b4aa8c4830991553e7668ec91d9e0aa413b8b309437036c8bf81bd1da606e4763954d03fe07f450d8ecc80ff036c8bf80c900fd553606d917f003a03248628e490192036c8bf81f51d92095476782ff1c923b4412a83991d9d286e1a88a1aa17f45fc765436f86de3e6e0dd933c87730ee427a436f86de3b840dd81bf1d8a3b7c283840b1dad0dbe0dd933d2a96036c1b78ecb217e3e6c762554b891e121476b9549880a3b6a1b7c5c904a60dbc8d3c1bb1d890dbe16381ab037206f47638ed3010a0c7411d90f50eb603ac3cf836f1d9d42fe76880630192036c8d380eb217d469e0de8ed3059206fc76f849103723b1c04281ab01b61c943d191a70c7142fe85f8eceaa8f176c31f5545939e021c7665543851a0bf2a7ec2c708fa18e20adc02d02b54dde07684c8a44f03f476751a78b8a09127cdcf9b22fd20868a98ec88c0b03f4915460385b6128c31f40fb81f6208476b86070c063b74863801b23ba140476240fb8c0e181407d8ee09043181c3028ee1104203ee9118ec904ae03ec7674821a34e1814770860700d203e44108edf037e0494250920d1d9e08d49bb48219d8a180c27f8edc8c0f3b2c3028ee101f2489c77186071d9e42a48628ec900a2093441046078c0e3b5c3028ee104a2488c2018ec9104353f441052279d96181477092271d9e09443038ed72a864dde76692231d920aa413b8b3e8c0f181477082510c063b749bb8edb082a3b541d085cb057203e48629223006a3b24a7e81e90c0d180e3028ee1083e488c76d840d1d92180c76b522785a203e440f82fe8c0b103c3028ed68c07180c9bb9226867b0e8c19e5543894603e4034808f05ae038491581bf1d8a3b7c27f840d1db939962e282d31d9a0b3476782db1dc6018c15a8e6526c555061698ecd010e0b3476782db1dc6018c15a80ef090a1c94a9ec7a30c710b9e24582e6aa670adc13b82ec99c7057408c8ce2aa4b1b4c771551b8a0e367aa8ac4851db553762048edaa973021c160871ea91f02dc05f848108fe120c2428ed71db23b7c771809113963a3c21a8ecea91702dc05f832701fa120423f8483090a3b3c76b8ed91dbe3b8c21a89caa8ef0ae407784a5093e3b7c76c80890902019ca3b91991ca61c7aa3bc3a90c0a0fdc2e58ee0a89b019c76780ef04aa00ec03c8703289a3b2c15c8fe31dc6129424f8edf1db24d74729c1b50362394aa26cecf01de095401d80790e1a1f74385877b0e061ef4a2685c528ca3b8c2528edf0a0e523c76254659d9e095407782bd048e0bb413b8ecca89b11f407792011db2127c771871b8e3612b2a1bc03b23a54fee2808edca5c746f440fc3991da118162118edd0a02469c7624603874212040928603103e16a476780ef0c0a172c76582db27f6127c76c89a525c60cf29fdc0f900d248ac0708ec527cb06fca5f51d381da01e2302c60507ed207e768860305a203e485f4603a6ee3b7420c8ed507423b8c40e85c7263e3b3c3e190a9103e53f4301868f23a63b429bbc5f907e6129c286842526e70144863523981de12b2914c4231dc1489e76e84191da945a613b92389d0b06cc0d78e528e372124900871b1db215647428ede8c0b) (q (ReplayFast.packedGroup 6 0x2de2e280b71dc2176c061411d80fe3b5c2f38ec5010a06b408180b90a023b742838edf00c61c8c3d091d50e7e0dac08e8176847301fc76b85e71d8a02140d681030172140476e85071dbe018c39187a123aa1cfc9339245023b063c1bf9234818701fc76b8ee3091e179c76281ad010a018c05c802f005a0b9c767954d22fe273c39180df1d9a1ffc2239352816f179c03f81730bf202dc16d85e0816f347ca8e85ed0cca048203fc0fb1c9204742e2807f0bce3b1405c8021004e030c765831d1da63b4405b80b5036a06b40a88edf1d8e12841c5931b26ae3b3476781ef049e08e48bc924c816f179c762807f01863b2c768831d1da603ec72480b7023a171405c802f0036008401380091b3a08fc1318ecf07120df43468ce106de094c1258ee11d92175c335811f05f60d549d6436f804e179c762807f063a3b4c05c811d0b8a02dc07d8e49047e002476882631d9e0e244288edb1f3640d4766931b1d8e0214908426381f6392405b811d0b8a02e4aa6824f129e484211fc2cf05aa3b3c766954d049e40d2061c0fb1c9202dc08e807f0bce3b14031802d0bba08fc4e7917f1dc23b3c76682d92a9a096c76981b301864d8c1b1877b13d902de05b82631da502de05b8e49017e04742e2807f0bce3b14016831d1d9645fcaa094dc84c702dc724847d0042009c00480f901c20b7477184092a2902de23e807f0bce3b140108027005a002413180b7267a552c77193d11d960c7476982dd29160382131c47d023a01fc2f38ec5004e00b4004826301960dbc770825b04a63b3c9068eca86df17742ec8ecb1dc60c7412784851da63b3c2f58eda84c700248bf8ecb04a6093c7708ecf0bb24a4477140b784c602dc03e42638042098ca478eda84c711f42f38ec500fe002420284071dba3b8427f8edf04c63b3c12d836f097615821b7c70b0ef61c0c8bc80b708fa047403f8021004e0024070836f1d9617a416c82351dc63b4c7668a1b06c6030a1b7c11d0b8a01fc2f38ec50042002418e902f1da64cac76642638bce3b1401080270012098a08ec02f023a0fea131d21f02023b4c906831d1d95047624a8edb1f36179c762806308fa128476f81b50172126c76c808910121c0c03f815509fe3b741ff840d1daa45ac724407f8bce3b1403180b900fe11f4250849b092a3b7c76c8edb036a02247cd87250fba13fc76e83ff134a3b5203fc5e7023a438438480fb1c920dbc76582631d9e01fc99e83ff08164a2c76a407faa9a45ac88b807e84c700b40048263059a0dc21b7c0fb1c92047487087090e6a458c05c823b06de3b3c05b826286df179c05c817b04a63b842058401267a0dba0bdc17b00f108ee127918b02f7001411b411d8bce3b142ad8ed30bc602fc0d682631d8e3b3c07d811d023e39240bd8ecb049e02e40178d9d07f617142ef823b1dc654f43af417b85b205ea2f1c55b1da6179c76280b902060084013815901f6392499e83ff080a102c76a8edb1dc24d5c01e8f9b291e3b3c12d89710991156e2f38ec50172040c01081b302b203ec724933d07fe10142058ed51db63b84a47803d1f36098c767825b086b240c26442638bce3b1403180b9020600bc21a82d1059a0b3c1658ee31d963b4c76681b3010e098c38f8f9b1db610142038ee10b921db48b184090e6a392499e9298886b00840138009242505ee0138021001203842f38ec5005a36740da81ad1dbe3b1c955811d0bc60902061c17b1d9e030c1738eca86e34a4499a8ee285cf0b342f040c38bce3b140d9808700c602e418e82e708fa128425180c31dbe3b8c3cf8f3a85cf179c762831d036602e4017837082f7179c76281b300c602e4017817b1d960c74173837184c61e741b842e788fa128425193631dbe10d4771417b82f63b1c08f811d005a36742f182e701be090221ac7a11e750b9e6ce817b1d8e047408f85e31fd1098e3ac924b0ed905ee3a081030bce3b140d9826302f602e404393430e8a3b2c18e855b1dbe018c01783fb0b8a0b9c21a8ee2a687128424d8edf0a663b623a2c0b90bce3b140d980630e8a4d8c3ff802f26863b8c7f485c521f24d4e76c86358c2a18d23a2c02f08fa1d149a1c5e907f51d16771848b0e8343e476c42638bce3b140d9808700c602e43a087430e0e030c1318ecb0e8a0b6c77184851db60ff420484071daa3924945d2a71dc11d1623e802f0042009c00480e107f617a47718485064d098e3a287a10ed61d043ac81ef063a098c11b82e524893fa601783fa9d0755342e78fe91d0501fe03f8ee0a22b3b642e289ca8bd74a2c76845e38bc617ac3354f45866a09ca2f3c00902c102e615a802d22fe02e22f0c02d22fd02ee2f085e6817300840138ecb058a0ae47698ecf26ae3b2c1638ee3093e3b642518ed70752129476f82bf1d9a0ae476782c51da602ec05c82b5020600b41378273051a0cd41a38ec91d8e07a47a287410de200ec9ee49c980c214342418f9b00121c7c383916b02c24cf221dc485094e3b6469b91150c2a0e8c4e4415b80620fec4e5898908fa128476c8ee31dbe022421d8ecb03fa3b3430a815b0816103c2008edd1c923b549a1856507462724430415b83fa3b3416181f51d923b7c7cd8ee101f6392412c803b2aa206d40db8ec502b63b4a21dc4a11dbe11f40f3843b1dc24f74994c5c9058e094c11c875f0f46) (ReplayFast.packedGroup 6 0xd0e4e7915305610ab606f92e285270e3c76940c381863b2c40f921b1dc6173c76b80c31d96000c770881f24363b8c163840708023b6c76a8293001201bc90a8ecd0b8a272c76d80090876158c0f142938942126c76f8ed90112098e2008ed508163b7407d8e491ca62722061c5c52779000e00185c5234e000c09280090b92172c7718ed705a20ab2001ced10006030c06b91da818703ec724806d1d96094c0378ed700d6030c0048ed3058a05dc37684811da23b6c1cc8776800703ec724800304a609644108eca80070a4c771812501f63924004826300063b2a131c343024a03ec7248073001248341fc8ed722a63b24131815d01850d0e1a191a68bc34524120426381f6392401d807300124abc76c849d04c50d0e1498ee3024a03ec724800900070b1c1a1921501c23b34001902f22f21c0c2f08ed7091e1bb22f0c0fb1c9201f403c803d0bce3b541ff933c86870b1c09280fb1c92002406f847d06861bb476b88510942126c76d8edf1db23a1c99481b1036e07bc7638ed31d9a0d1c9a581e91d910d0e07d8e490bce030a149c12501f6392400480b905a23b6c0708f9b08fa128c24f84a51dae3b6476f920101121f0c8cc91630c761784957803b1d924da47659359205e3b4c766934b05260d1c1a193ac8bc303ec724825304b23b2c9b48ec880a30144862437180660ebc1db83711da9177e02791d68baf3b3c764855b8596550a1fac2fd04ea3ada1b8c9a51db10d4615c84810b9648e43ec91990eb2498a1a0d1e31dbd0b9e2409206847f3b5c76582e71d9208fc7718fe327b90b9e0398009210a3b8c2528263aa363b7a11fc2df01be0024a3b944d1c9107fe77184a51dbe019c7cd847d03ea07f47648ecd056e394c0ff423d9d9e5534251849b1dc63b6412081f503fa3b2476682570ecd056e0ad8350845b128411683fa845f3e6c16c82d305b63b4c7668ee30366021c8e0422d9f3600c41cf83af076e3b5476c847f048e32c476689d31dc50566127954d00e60024383815882f7129c127954d1d2105de76281b30eb9047615e954d27723b2c87793ce82033b843038ecf0932002407d80ff1c9204041278ecb05b6176c73b4101883a3b74aa68499020205dc7668703023a3b2c16d954682ef03ec7248073001214340acc07d02ba4cf208ec07322f240bc8af85c523be3b1418e8ed305ba18fa080c0ff0932002404782d727f248ac0378ec51dae10749fd40c39d8a0494aa68ecf1f363b6c00480710006214476b80e3018649fca5f40c3aa9a207c76740039c92179caa68ecf1f363b6c0048ec51da20e6400187772679000eaa68ecf059a3b2c1678ed3063a094c1688ee30b920b2c766902f22f21c0c3ad90e1016a0564001807a81730404860407f8122049476c8ee1090e39d2039c02f00fe3b5c039847d047d01ce1318edf00fe3b5c2f38ec50012140476e80731f360b9c76d80df068101ce03f8ed70bce3b142808edd01863b2c1318edf0042009c03981b31da603ec2ba86d31c923b8c05c921d1db63f8c7679351071e3f5205cc575016f037c865407381863b2c03f8ed700e63b4c05b82cf05aa0b747678ecd1dc6021c0f785cf21de4dea05bc3710bce3b140618ecb02ee3b440398ed300fe3b5c2808edd04c63b7c05b8ec700c602e400491d5233a05ec117822d023a3b3c1c4931b06fa3b3419a91c504ea0bea08ec24f04a20472117c0c31d9602dc76385e71d8a018c05c802d206a458476681e9068e444c98d8ec9269609d41bf915d1d9d05ee2e7952482ef01cc76982631dbe156ca92407380fe3b5c2f38ec50a023b740618ecb00c602e4081831d0ab63b8c0bb871f23aa461c8cc87070eb208f42e583f51dc201cc0bd85d680e7030c765807f1dae179c7628063020608bc3778073239108f62f38ec50172018c38f87592332030c765807f047a3b5a2ebc4231c91156e0618ecb00fe3b5c2f38ec500c602e42e783710e3e46643ac823c86e3098c76f802f0112436476c40c38bc2030c1668ecf2a9a179c76282d91da606cc732436f893a432a173c021004e00240718f9b01c2125c76d4177805e05da131c5e71d8a01fc2838ed682ef022476c849f088d02de03f8ed70bce3b14a5f80b71da605dca92411da452392205bc2631d9e02dc76585e71d8a0c7408e426382ee3b8c010802700120b4490981771dc6179c762807f1dae1294a5f42398da63b7a08ec2632a9a00b41738239023a3d1476642e780fe3b5c0108027001211f4240832701c1098eaa681771dc602dc76585e71d8a01fc76b802f01be0b7416b8ed31d9a0c7411c823f890e111c76c4177816e3b2c2f38ec5035a021403f8ed70172173c247817705ce3b3caa68e8304c6392418e823f1da50b9e0bb80df00fe3b5c05b8ecb0bce3b1400482cf1da60c74283850104c63b7c76e8f9b06823b6a0bbc17700fe3b5c24780b71d96179c76281ad010a018c05c872322c6098c1738ecf21de3a0c9178e4906d700140aa915885cf179c76280b71d96098c768831d1da601fc76b848f035a02e404280630e4a1f142e7802f07124ebc72482ff2506033476d844724023b62131c07f1dae123c2f38ec5035a02e404280630e4a1f143919163016e3b2c2e7823da4c208f20bbc07f1dae179c7628021004e00240718f9b01c23b6c24b94be816f02dc061c02d0485)))) (q (q (ReplayFast.packedGroup 6 0x1476b806f00fe43420adc00301863b2c15c954d01f6392412785e7023a05dc76980051dae01bc00484830922122476d8ee31db20b748c6411d800a3b5caa480bf81f6392405f80051dae000c0618ecb08fe3b640bd89ca800b01cc0048005017e04720a8c073001205446cf400581863b2c0028edb02b603ec7248003049e0ae4aa686ec823b057408e415b8b9e172c0808ee2823b001476d800301863b2c15c80fb1c92093caa6811d0b8a056c77181010dda43ac2468ed91dbe00141568eda82b703ec724800301863b2c15c824f2a9a4f3a08ecec50006030c76582b901f63924127954d00c2047477185cf091e27bc8b0836b21e904760028edb0006030c76582b901f63924127954d0202172c8758ed9276a3b3481791790e0601f4953933d08223b52002c3f30006030c76582b901f63924127954d00123f8c11f84811dc60474766808f05ae03840358ec502b6219c03088090e3e13243818759000a01f40aa823682b706cc0f78ed2823b030c76580fb1c92000c7f18ee307e608fc039811d1da60b740ad81ef1d8a4a040468ec703620d020f7c1b50471056e0618ecb03de021c24080fb1c92000c15c824f2a9a0184039800910121c7c381875900fa08dc0aa8d9e823b030c76581ef010e120407d8e4900060ae4127954d00c201cc0048e850e3e1d642f582368187030c16d8ee30006047476d848505a63b3404382d91da60ad4068806d2a9a03ec7248073001208f476481f502b6088c76b822f1dbe08b42e2815d1d8a06ccaa0422f81f639240308073036e554440480350faa0dc2111c2230b8a4ee2111c81d1dc20a4c111415b81f6392400180c3056a0b4c766811d1db6021c12d8ee104c63b5c0ad822e84c71774131822d1dbd08be76a80fb1c92000caa680c305a63b3411e8ec9023a3b6c1d093b901f63924030807300121714424815d233208bc762411d81860b4c76682db1dc6000caa680fb1c9208f4764829b04b63b847688407083a104c76b8edd1daa20ec08e429b856a0b6c77182d31d9a0b64769829b2a9a03ec724807300120b3416f87030eea01f4178837f0eee477499e42df8f8e18da166c2db1dc6122c2488ed91dbe0ab62bb836e853703ec724954d010e018403986151db242e476a803d00f21c0c385877b05da0bc413a826106fe477476281b31012124476f857724d602745b4423d8076095403c870b03ff1deca99415b81f6392412a8ec903ea4c8a061c06d000603ec724800901863b6c8c68ed903fe3b5c14d815a83ff030c76d806d001212540708125080e3b820adc0c31db601b4004815b1dbe125c11a80e11d9a049408082cc82b7121c04480c31db601b4001954d01f639240ad81011dc60af472986f30992171401d93611d91056e00180fb1c92002409280e109323b8c2e382bd1ca643aa061c06d00060b7c07d8e490012030c770812504b603840ad823d1dae20740ff824082b73b840ad83f91dad056e2e2847d01f63924001825b2a9a002440e8ee3093e3b6490087c323321dec3ec92390ac6078c1bf941f05e63b3413a91108187000c07d8e4901863b5c0ad85c50bb63b8c15e829304460a6e12a91248447553407d8e4923a600d4003803d0076212476a8ec90f8616dc0fa877b227a088a149c48101f63924aa687030e1a1ef43ee871a82b7030c76b800305be03ec724800926c23b2401d825523a61c2c3bd9465048207fc73b40c38bba056a001cecf00063b8414980c31d9617749de40c385363b6c767829300de002418f80c3090a11fc7718ed905a2024407040c3863e3b44767829300de00240618ee305a2486c070816b07122f7a061cecf01860ab476682bf05363b6c7cd80fb1c9201841fa80870e3e1d643b6831f052601bc039800908763b6404880e1059e17ac769443b9d9e030c1568ecd057e0a6c76d8f9b01f6392403083f5010e1c943d1863487eb3b44767926523510c7e1568ecd03de0afc07d8e4905363b6c7cd8ecf0526018406f847d0942126c2518edf1db23b8c72980870e461dac1fa42ad81f63924156824b0bad0ab614d8edb1f363b3c149806f0186002418f9215055a11f4250849b09463b2476f8ed91dc607a40449249058e458c2f19160863f0a6c76d8f9b1d9e0a4c03780c300063b8407d8e4900c200247668087057e40bc3ac916308760c7c070847d09421c8c76f85e39b8e3cb4762431f9d9a024447d831f1db110ee76680871f3603ec724806105a20b3c7718ed32352470218fc5d9059b3b8c30a88fc855b156c767429b9d9e000c77084070527207c39a8ed700063b8414984131daa0e840808ee3055a0a4c07d8e490012367412582fb05363b22156c48f23120c7c0f78ec90e663b32149c2ad1dae030c0048edb0c0e3b641668ecd011e48549068ecb0bc601ac76280fb1c9210ec86b82c5052510ee0d98292859b3b5c06180fb1c923b6c3038ed90dde0b3476582bf0876366c86b42cd855a002403682cd112d1bbe3038ed91dae3b6c3778735a36e3b2a377c0c301f6392490087bf233a07bc15f90d724363b8c8d48eb7059e479a303ced71db6120407d8e491f360ab40308073001202449068ecb103e178c76682ff24360b3c7718ed3235252e43ac885f0bd70c746cf45e3801221f490a443b890203ec7248f9b00c23b441c48ed323520c74a5c87590ed9) (ReplayFast.packedGroup 6 0xed2090c1210b2d098e1318aa69b3b15242a88b208ed749643b54afd999e2bf409b8c289b3732cc30f8cbc9a8b2a6c30f8aa29a3f02940a142c1858a0b048084c6d964a319469a94871ae91e8631287a08eeb03fc3ba435184a20d42143c623050d31760df927e989318ac972426b8b3a09aa144c59d0511306e2928c1a91d7036c4754c218a9e4b4a007c1af001d23d6127935a8c07121c47a4295852a44e22f4c5e90c052fb60dd8776969703949394a45806e4eda44dc493113508d6036823494371b94a0346f38dc21bca1fac1a307e907060418bec831b07040c649ed81ee53624eec3792465272633892d092d30d5c829495d8c3e2d2a4a7c61f2579191e3398646922319b496548fd8c46461247dc6732a2523c631393c8877f189c1df48eb86ea3512471c51521bd22fe07592b089fb0d4c27e43b98a9e52221d7c3af077122ce0798f88912f03cc996487d80b244ea433c27921550b5e16b92c490c7149c372858090bf050409f859690a318ac25a83e108e5212616c8244907715241e5851b25f120b61b1830a9043027440fc62f1f011bae1b0912e8b1b16142c686ea903b167430846ed8dc61bb23f7d109209d1f3e217924f08591f1e306895c86170c2c89747a38a4e13c208dc10f023613c23d0c54d29a11e7e31792d88f3b19dc4b44775893201d23b6c51911e11bfe2a7812f0dfe1a7a2d6c80d0fc216b435c939089cf04dc273476b826e153c0c9428b812a154484f828a8ecf083c1088c648ebf1664139475d81fa078a3adc31107750dae0aa836a871b10dc1c686168eb319c497346ed8dda1b623a3c6810e8b19b48d9474386e61bb4a91472584261c923a0c6e306a6511a39fc6b3061620e239ac48109551cce02183cd13ba0262392c673107e1aec40887890ca11c8e3138217101a1e04328c6510b5905be031806102dd1c6e2a386732a151c5e09a8bee863f019c18f47158b0a1a0c32a46f7860e3082379c68d0aba18ec36a46ef87c2170a376c6e3073a3a3c36b42cd893a0b3231bc0cb24dd18d64718635025e04dc522463594f604b462440af81e602ba2efc28d0bbd181e34686d882a709642d4807b02a60f4209cc107027117ae162824b26ed179e24493388bc7016402a81a88baf20f432485aa8a0716ec2c98c7e887704440c343f581e60dc602980aa86d704b40b688bf121d0d0632b909c864f146c964431f98da123c37b43198c3e1fba179c3cb27290bb632490a485bf1914320854f25cd0b361d88446855b00bc00f814285370a6c097813515c50a6e589812d18990a4e048849d269d00160028f0f1dfa09dc7844263965a04b4637423f896a11ea11dcfb31ece058c75642399a0e18946a742378372406a117ceaf045e3cc40b48e68845f059c0b28e56845b0c1490442238c5a17020f7c661220d05ee1d4871682ef13c420884f482b713041e5854d09c105661828911108a42520a8c62f0139047607b80a882030d5c8a240fb8d6219c418c40c38c5e317203fc483036e202203ac2dd26a901ce0888502800f120c074844d0a6605e43a387430f9e1c5421c800701310016002903b04f63fea002c27f04f23fca001c005000603f476782bb1da60af477185e71d8a01cc76b8507047101ce00282b71d9a0af477182b921323b2a002c003018e0014a478326800b00148ff8ed0800b000c913800301c603ec72480610bce3b1476981b300e61c7c3ac88090e060014765831d0475001607d8e49000a00ec76481f50006032c8bf40058bce3b1476981b301f63924030800301c601cc404870301964f140028ec880e73b4c2f38ec50006032c0638073010e02240058ecd1db201d476481f711663b54061807f0e0645e408093c51d95040618e82368187000c06580fb1c92093c85f407f800603ec72480bf064d01d62f38ec51da603ec72482552a8a3b2c18e88ea801315d41b7400581f6392412a800301c601e2001c0051dae01d400184a11ca63b7a001c075000a3b5c03780c31d96000c07d8e490012179c76281b3036a3b4c76f932b1d9a01fc0a8933d10c615d4910407f800a3b5c07d8e490006030c765824f00ea179c76281b31da60024037932b1d9a0ae4aa6807f0e061c2c8bc877b205e0bb48b485c504ea3b248a883fa80ff03ec724800301863b2c127954d00f901d603a80051dae000c0618ecb057203ec724824f2a9a01fc76a803d0992253c044911480ff0404766808f00ea001476b806f0006030c76582b901f63924127954d00c2002403f871f01123b6424d80e105ae3b8c08e85c5129d04760028ed701863b2c20089ef0b923b82080c0750006030c76582b901f63924aa68061010e1c7c03fc0fb1c92000c0618ecb049e01fc76d8707017e3b540028ed707fe056205fc03d23a501fe03a80051dae01bc00180c31d960ae407d8e492a9a0184004849500fe040409280e105ae3b3404380bf0e3e1c1c95383fd1da902fe03f80051dae01bc24a80090202049407082dd235101fe77180051dae01d400180c31d960ae407d8e49080e10140ac8ee1105a172431c4075800a3b5c037800301863b2c15c80fb1c92093caa6800908fa179c08e8177267a3b4c9958ecd017e3b6c03f8ee307fa3b5401e8075080e1c0c77091790b9240ba03fc15b1dbe000c0618ecb0572553407d8e49049e179c08e81771da6)) (q (ReplayFast.packedGroup 6 0x3ecc7d682fd053a3a44773845711892546456894d8002005c0358069045e0084499493d82aa0c14682423184622564000806d00d6008400b81551f3a26e4499c1d7028523164cb8efd118924a67d38f5a90e7398c1248e6090df05a40b38f2e9077092c7cb47a5a322149c33084f080030ca400047778c5a51622bfc6770c5a15fa380c305110517ae35892e08b9b14543f744f9860a394a1d5c35d014e18bc15942c58dc23492099c6251075000600088ac804b18943a240019ed2264406a80c700de01ac0348021002e00942698149045e4e8c0ed87770aea00044a6813502633cc47b185071ed500060358069002e00842698149045e15d4286806d026224a409a94271e9e1534000413180d601a400b802109a6052411d822f0ac615f4286806f00da1a0484688430fd613040aa85091b8a370c7d78e691f323cc43d2848d026625f41ab86c90c3a208c7cd91d0804b264406a806f00da01ac0348021002e00941628933029221bc117850d0eee08ec84a8845109e1e043d7838312b2243ca35815506ce04c47d78e691f3212042f542c5804a264406a80c700d601a4162822f03b6068c0cd818f0eda01ac034822f02460eac19a89290cfe14647da8f171fba4744a30893d24610eae49483ab235a25421d5c789109e4252012cf6913860094162c52500bd00967b480d5018e078c370897501aa031c035806903b608bc0cd81a302463da44a68873289e264406b806f00da009400b8023060a243c34381550efe37147d78e691f323ed4773878b09f213ec0728037225e1be47db8361058a0d8c1b383ab0b9a3174768898d084e3ecc7dd870107ca120486b82bf044a17ac7ff4f9b849e3f5a7c4c4ed18a116362c68ffc9ed346847afc52b00bd16362e790088b17162c2c64f4584aa3a624f9c05b13e51d0e1a9837329561d0a79ed1230dd92d7633e868116b93cee33386630cd217cc8da951c95c319fc8278ae1070a0954a304f338392468ca284f2d8c560fa48824f2787c253c2787c2090ddd3c2630783e50a5254e43524f038cc214a48834efd8a9e04bc34f4ef5a32a0c92771c44d10813b8630a90429dbf02349fb4edda8620df23d9c45700860e8417387b3079d35ae04180891de9127624e8d6a8c73121415e86389db70d541a44ed985ca305204dc47f089a12a48dd809a9daf021c04180891e09326e64d8b129dab149427b4ed3a11613d2768c067091e466a6cecd9d0ac13b3e37092c685df03bc1774ecd998233d41b18cde824319940904e918c5e08fa6cec6e10dad326e580855119f92e7e5958621160d2b7624284ac91cb06fc2c047db8dc24ecc3ba85808e2b19cc109948d0e291dee92f84268bbf015411245598a92538a255d08f072735b42878d3e872313b40a3433d836a2392178cd9d160e152c68842bf893e1102032c08f259d00067b58f670ab2000476a8001081e3db4038806504a209349cf4065800210347b48565090612a43ed877b0fb21edc3ea84031ec2103c7b68065067a3d6415c839305e209d41bf849b1e7a0afc041839100050afe032848309363cf403f82bf1ebe4c6c7aa449b810a473219ec12500de120c03284ab067a3cf40d88809058a0b1c7af8b9f1edd0cf625580f900de120c0dc82bf1eaa177c90a8f4309360cf47b242bf80ca0afc40481b5253e3cc2255c087010602147aa80031e7a0a3c1c8c04b1e4d00062418e5701da000420583ff1eda3d841299331017d00062558f5901fa395c076848300ca36e47b4856509523b3c3ec87d51e861c1c56e8c9b1fae02fc52280011ec2000c40491f1053a467c16282c722623d7c7b7839124e1326e07e8e5701da01bc03282531eda10047668f611ede52d416392b5045e20247b281bb010e126c90a8f5495bb06ac0da81b11e624c7479e44ab9cae03b42418065049e0ae425587d90faa1c1c8c5807d017e00047b0880907fe06c479e929f045d12ae24184aa8ab33d9c24180651ec62b7472b80ed1da23b4c7ac824f05723f8c4328c9b1ede17147b684171ec200f405f8fd70e061c1c2ac935d1d223d949da8f549da703b42418ed30952158c07e80650a0e15642aa8f3123be06ec9498103022e07747af8f3d031e0b1404291749da701943eb87d50f92141c79891df004e045c79e80850362202415a82c70c0a3dbc24f909b1ec92b767b18f6709063b4c3df91990f6a1f6456e8f690aca12a476ac0e9244a000a56ec0710832108c7b08f6d07422b74878939e9da73b4c7b082e709f6172c7b484231ed93b4e20c8ed189f63da2767c03b04963f5a766cecf1eb23b342078e569d9f17642518f789d9b3b341278f4e9d9b0b6c12d82551eda485c7a148ed91da1a4a765c3731d930d4c1a44869a0ee21a48154ec78536284c09b8a489d8b1214a074eaf8a02408274dc6d71d1e1b62748c087056e1c7a5accb5916c6146c5ab4e87810e020c7814e85814e18bc63f4e83a946303c3118d729cef084c45b85fd29fd39d61ae8b2c9ccb133c0a14e599fda1994978478386c61e0a729c68120993926336941a9b8f146c45d4d9f8b06367a401c60b1d3515be69d862119f915ae40187a7070615bc2b54d9f8786088a627ce5902ce3cca525c621187d2856663862519b51dae0ba81370ed521c620388708b2f165ca56812f025a313a2cbca81142a04dc52543b586c6) (q (ReplayFast.packedGroup 6 0x334c95c8c29198e43c62a48d26990715442a28c8296072c642a18b029a07151468150ef841e51aa875c09d1ad233bc6568c0706ca335a870c1470005437e3408d2729e61abc09b8b2a9567153c2a38ab2985f153ca59436584c20d92615cc2f0a9230aa86bc6b30d5e2f52868d0d90da91e761ae879c9313262492f86d4a1170f6ca784afd95fa0c6a7f3d531211617fc69c8fe7165143065c590bf8bfe34e264dcb01193541765258c6a96ef2ddc2ff905ca15f1abc4e450ada15a17fc3be50ad9aee188468d509587d253c2796c2092129170e31586ef1e5a0ba410481231ff651821eec5f90c563cb42e1813f07b942ae37490b2a13b29fc2a6909ca13f2a8c310909d8dde29ca84dcc3f18d610dc62c50998a9a341a5bbc51117152dce5bb855115612dbe2a68aae96db2dcc5b6882316dd42562df866509dd422e84a908aa12f03f417e508ba1162e2a84ad0910bfe34e42a38d64a1232e742a38b8aa10f421c59f508b973a2d3ca448ab8a0af032c06f84bca0871444821501ba0ae2e2a2ddc0ff09790f762fc83dd0cee04942dd86650cbe406a665c515199542164e58474a0ef0fbc6924fed87d24c247f648238d5e208a832d11b02254176a52851914f51d6609b875887af0f5c4c750598a9233a268acf111a293ece3598fb2a0af151c2a68b7aa0a74664a5c504f87ce10bc02684f6a08b14448218601295d410e28a8b84a077489421450378cca217c27850358556177c1574b0ba9d217ac5855031a7fe13c25e1c54d1785406e43e84f4a013144428c8a3c9fff153c5e142df825e0b7a1ecc53f07b13ff61f392dc9ff71454a654ff38576456a145c62905153fa628c851114f13f9e2a792ee8fb71b843ed4d9d894a36727f1c173208a353a7ddc63d0c7603827dad49d25193ece3578cd88b2b34d42ca8fb31abd16562ca854f163d3ece347851b18d93ebe19790709f5b04dc8264fa78cf242ca1ecc51507b1372e6e5853a9f4318cc7cdc261267d0dae28b836a9f2f0f0c091950e9f274c1c36b47db8fb61b527c6c35522893dae06680dd03b53da637181d3039a0e2ca6f92c701c13c4e27884cf1ebd23f618388fc9ca71b8c1c78e529e233da4789844d08963c42789d05708ae3c4a7b4cf1520ca114482c4f638abe18fc36d4f5fa0ba06a27a6c6d9259a1b5a79ec55f13a93c5e30488809dfb19cc8564e99a92a082474c4ee787863b7e9f5892e9da7149ca33493d8d0e24f2760c6890fb652623c1c3070f053a6e29f910a9d3350e41d540d586ba0352748c0a908e934c61b986e32a4634c436b400180023b4a032c00100c93a3e0008ede9ce3000479e4121800204823a1c0010e851f6e00087da90fb000443e4e5380023a6a42fc00110bd1dd600087748ddb0004376429380020a4a6e2c001231902e600080b880eb000403a4d9d8002547a692c00125b53416000927891e700044794ce180024fe2631c0012285275600092ea93a3000489149c380024b022eac0010ba926e60008e8e92d300044b443c180020f024d3c0011d81263e0008c6292b30004a1f494d80023382499c0012a5122b6000898e914700049a8488780024caa442c0012565220600092d490f3000490e40e180020382402c001212d00ce00080328fdf000484547a180024242322d3ef27850f662aa87ee84d71e7c13542d58c5e439a118c001014e39bc94d85d5035108be000868d0de649e20adc62f28ad04ce2a683cb0266190c3228887272905263d093f081b3084c2c283052962504a06bc27325fe0b5436b40d58c5e029c15840c78002074c79e406f85e650bc0ad406d8d6242ba035c1b90336076a034c00101162784019908b00bf0f64277402387ea068c0a18147022a1e3a010c3470311005e07e93f28003017c01180c700da01ac0348001110221e447c8885002e00842808f8d1cc6084c12c88a30c1e3e82010c0c70002017c47c888510f2269c011806d00d23a644ea8feb04b2183c81b40178046031c037806d00d23f9c74a821304b2228c30790308003000402f8021002e24cc02f8149134e13dc06388ad129a1a6c00086e701b2035c06a822f0826218c1c593071b3908be30680c6829325344d380c700be0524289860d0461052600b8001004205244d3805f004601ac11781d7100a3ce44ac93a6929b269c00080c700be1b9c352868b1372253411849b9818e269c00086e70d4a198402f8021002e24cc278494d934e000402f802300da01ac0348021002e134c2898149045e075c43d8805274e3ce2456c9a7115a253402f49a79ebe031a011c001018e1b9c011499787420f32117c00100d601a41cc822e93230c14091904c931b1904325937092fb13043ac4901841251aa063c0c71201235e31088d692df09246c24023802e008c4b7821e818f031c02f495980da01a44ac897d1ca2092472a497d849609547a6496f80020d6400b8023255239c2063c0c712dd25d633b862d13a1256603680691e7e393c1278f4092a33d3472a824b1e8123162a88744818f0cbc06b80c700da01ac0348951115a23140aa8f991cd2093c12582531f4a3e4c7dc82fd053a107420b8e911dce3ecc7d68457134d2316036806b00d223140aa8f9904a639a2462c50d211a21143f085250002035c063806d00d601a40aa8f991cd23ee4127824b083a105c7d28f9303ae) (ReplayFast.packedGroup 6 0x5487a852507be4c348d7842e8bf72c0c2a88d028ae308bc2198525002a1a3c2fc857104360ba445a83e525860ab492f84248ae308bc33f85f90866149400a904f145a17ec8a185712762347c9b245fb8a4a19e445a859103de41822cad0f908e515c64548ce888c32a842ff8a22886710cc8608b29221204dc5bb8ebc886710cca148c9b08c215c45898159142515c6219942908c215c469d8a7f0ade1abc14d858e8ae31184763857088c3325c5788fff14a510ce2309143060a1ae435b84330c022ae42a78b8a88c3450c2ca860117522e2c357858708c1165669a8b25026e15c640d87870fce1a7a230c5110982223222eccb31a6a056454d43d18dc60dcc303422f802a19b411783d108ba15c42308c6b0d5e292c8d88c232a6a4232230c015045e0f4422e84610ae30f942fc94290c56443c649847a88c308bc1e8845d07ca118485685f90ae228b47964571a212118611783d108ba212c95c83e50bf2255c10484610c8d117611783d110e2117462f822f18d6292c611868128fe313222ec22f07a221c48478fe7045e0f44336867f08ba51ac8998209108a200c30e910b1055117664b8af1191232f409b86210d5e25f2117d1250cfe448c1178c5f164208b454943d18d1e4c5c89d90430b4e450c69389110d5e1e2405dcb2b122e2a8a00ac015017612d487a40bb802a02ec2fc82f1224a448c61b8c5f180e082410b86ef1abd005600a83d10c7a54c400a83d1096a02ec25385f908ba0f942ca445d802a2e9c1e8c45d2a620f4428680150176129c2fc857107ca16542e1c62b1fd91656516866d25723cb442d8bcf15e2322465e8ca30fa6025443a457187a2117481d43d188ba005405d85f90ae20f4433f85c28ae34d946bb85fb149e40ca22ec45d2a6a15c222ec0bb08ba50a49b280150ae244e45168ab48ae302ec22e942926ca00541ef84a70cfe42fa22ec45d2a6a0f4222ec3d101764ae400a85f908ba11861f28a2d1e5a44e222ec0bb07a21a4495c8c6c87a302ec95c84a70ae1005600a87a1096a326a105c54519ed005600a84b50416445c1058c6b0d5e02ec5df8c230c464d02105c015096a02ec10583d10bf233ec3ac8f0f0b29082e00a84b50176082c1e885f919f635dc3ac8d270bf608243778cb287a317e435a93650dde08243ac420b802a12d405d942926ca445200ac0bb1282167495c8cfb139219fc95c84a70cda215442d86bb0f161f4c5be87891a4e0c14a4a858f1336011476e881b025233f45f989bf012a1184105845d074600543dd83d099f71abc354910a986f08bc891946b18bd1d663ac8d3b1ad2522459547598eb22b3c5898b2115e2188c28d90de8eb319b461b86bb0f1252543368cad192e146c3ac4c37aa76534c31181370a363af45e74b1196222b5c2a68ad49623153c2a88c36960b33ec588854d160933ee2a7855119f53cb633686bb1a4e0c143c4850d1e5a0c524e4c9c918993b762888b1296fb1f9c6118c9715e204dc34f4ab59a4e143476e858e8b7b2ad42a88b7c8aff448c603422fa24632b205dc0bb06b216f42bf822e96532ae42ff8b28a21344245b044339a6a10cc592422f8b7a02ec3478125045d450e659860116c125b628c8a4891531464182866d15462a6c2c3896d11513b3e28c8a52845f086c25984bb13a208bc2af8ecf100916f605d85bd227b18b433b90e68b7b16f489dcc2f0c0214545ce51398a2a32b2819cd27196516f62de867901760b54253913918be316484d9032a2730bc49d890430bf644e46bbcd77284232e289cc0bb05e219fc092868d2272415c43c9522a273334c67450439abe31945928cb306d62a6a76ec123261916562ca860120852ff624b84991db902ee2fc80bb03be2e9c31682e8974f2e9c31ec6e10a4a04942fc868d0fb6157c402863d258e0b645fe85f10cca0ff449b51258a2a2c842a28d46a17f19b42b891330d6e21143c090bf224632b46b48c5f060a161ca4f51238a7e444e2a58b1aa17f357c94a8b24a07740ec2fd8c2e98db30bc6369534a08b14546b44c6d8a2a32b46b4945f098e351a617c5151abd15c633685710c821a04656929515e115c667491330d5e21346b488070ae102ee05d84b50b7a21c6a148fe68b7b16f43d0c7a11626152c69747a18a8e153c59045bda08a31b488a40bb8bf225042de862d017642b4a98867f16ee1e845b78b01217d1e868859470817719dc346859110e217b4617939b0f4202ea4a0cc9b276219fc8898fe90a2225046268d3b1a52131ca2f511399364ec4889511798be146c6265115a21633a43408941184632b41dc8af0a22733a4885c6af197a34ec86f8c6aa21317fc65c503b8a2a359279dc6011739347e1ef862f0f1e4c3426684cf1a3e31fa63dc30518f531b634793db18da169e2d3861f28d632f2649c9cb207532461ef847a97fb17c49f485ef07fa2ff21f3c3e700b213da0c1c355005e006c631893304ce060c0704c2f8cba3cea5b3c6b30d5e2d9a5c2c43f217210aa5bdcca90a36324a5b9cb730a9615446424aaf985e323c2a58aea8ab315645bd854b155d296628c8a5896e72ba42a48aee8eb304dc41e8759223a52da5b7cb730a9e2dba559cb7f0aa22ada461cab311862e124a0c94119210f761f483dca20f18bc8a2510594e617ac54450f5a1ea2c1c2a18b1aa1eb15442a28d06998f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c40a442e982b21182117c1590d1e14b4599415989ae0ba40ac868f0662052400a86810d2621143c0822f0ae20bec5df82e50a4a411a2b8c67706ba18b492144d785d2052400a86810d2621143c0822f169d1176a4a890f0412048c22e42e982b2052400a86810d26213c3d788450f021abc17484d718be470c5df946914962c6461f44d7802a1a0434988450f02525448782090246430c22e809d21d62afc663445d87ca4d12174c6af173a2d3ca4a890f0412048c861872716322e020acc14905d205621b2c9cf05550ba600a86810d2621143c08c35045f243c09188b482b32dd40a480150d021a4c4228781186a41fc5ee81591486243ca4a83e9024608249a24159986a33bc0a480150d021a4c42287810d5e349c48794950a92048c10490c319c905260ac8149002a2a6c3408693108a1e04592891718c905660a480150d021a4c4228781101a1abc30f8ea706ca05645588a0523de28f20acc365002a05243408693108a1e044068ea71562187c3578c4d045e2b8a0a4c159029211720acc149153605640a4868f066215c20a4c0150d021a4c422880d1d4e187c1748211161a0d943498845104a2efc0a48c4c86cb0ba4347833102b2187c586852114910ba600a876d1716135c5a7415983be056400a86810d26211441286af1a8a0ba43a38a9b229e2c345138b0d11b229042a48a3a85d31a0434988450f0220343578a1f143226bc26b85a5143905660ac88b1002a1a0434988430f16211440682e9013a0d94753914f105a2ec2174c0150d021a4c42787af10861e2c422878105d231940aa8305292a0e14124832485d300543498845104a187c58688d905d105260a488d9187d056656e909102b22e2a56ec01517461db63b68b4e916300543408693108a20343c088b115ba33c25bbc141027e34925b8c23318650d9600a86810d26213c3d788450f2602745bb836517a6470c5b249a79cde269c0614ab18426135c50e891715612db62a5952e96671a3c198851e916322c45b88bd920fe30c2458cea7166622c41088bb295bb00543408693108a209442386af0c3e23643a28c2b15ba24b45b64b7d946650f45f8429b9d8e0a6c53f4a438c42339226bc61f211a210c3578681060a135ca38436586ca0d8c5218c0096ef28c483d8a5a91b3187c46c4b299a6650f454c46378c6e2212591c6211911236646c858723fa08241e183e2963315243a3446188c2339a588c4c1190d2c0e25a89370d823efc87d93c695bb187c357866d0eda30ac41e4abf86c6290a0bec7ef04d2081a08cd1df02c204640be4ab58a8a28fa116caa3045a2caa4eecb231532245c63545a5a8d60f0c2d28ede83e703940f94183804e060a4e9c67329d104ce28d8132939303bc56e486781ca219a176c64105d9257e28a8e9a8043070c010494f81fe31724a0c593211524660428d6a8aaf13342ab49118ce64e82482c67328e522a635793788baf19bc2eb488d88fe274a43ac0612649054e01d8152864f151c1934871857a3b12432c0db13b907ce02181f2871b18841c645038c56140a18cc6af06310bb635a82ec845b1a04116413982d204e2003c1b1000d0b1e16393ce909719cca584823849e21923f6c6b312091f4e2a6894e8f4352ac6314289802a1a64421878b28820a245ed43e381aa0f8c94d428994660a245e6882d17a91db634c88450f02203435785871dce26ba327c64f135d1d662a28c388d3f1a04a3e40a5803e029402d8c7e8c8f00546698cf92a5d17fe31d8e7089af19b42c3934709ae1be22dfc53f0a962c622d3cbc523de2afa2d0c67f0e8916561b98f9288bb1174632457199661486292811b0ed9147e91d876c85bf1acc3578c78845f19b416f895e842b1afc36082aa83df150484c4015842a147c00a8cad197a294c6cd85210d5e19fc674853f1945005628f8215002a3fec0f793db27624d942d38ebd06ba029c6af81231fc606a20f7ca2d045e07bc1ef8681042a3fec89988450f02147c674931528d64fac49785a12232357a0f7ca2d042a1a047fd8ce90a3e07bc2a4859483df147c10a81ee8a3f085400a822f07ba147c6568cbd19121abc844451f802a08bc1f282151ff60f742fc851f18d6317c61f86af149641ca28fcebd28d6048c10484f50cca16fa174cc6b18be1fb461f4215845e00542fc8c1b0cfe08542b882e9197a32243578ecf19d2150c65142e9842a147c117852502361a3c197876c842b1a3c00a822f183614942fc83e505d224dc08d832f0c3a18b42668445042a32f46448ecf26de328a10ac66d0eda288c5249105297628d20acc1591a8a2a8ca108a4882b319b48468159108a31ac9ed821488c3056461a430194a651ac524422f8d1e118411791430a3e056498b429d853a0c02230c67f08c250a42d79133108a210c3c0878b0bfe325c53f8b8b189a52540aa8305049a0c922ffc5af0bfe191c348ca5317863222323c5f928d605641048aa3213a427c48c45ff98d6292c4118c3e88c34304884846102b254c22cacb810c0234622b8c5250c3a4ec425a83df0b2a109208dc11b23bd147e5118601153510ce64b851f14a508be69a8601171507be79d8d5e802b10cca988433045e005434785f9262e16442b886770a4a22d40f7904f20c115c6219868f262e50a45888c6b189a50a452590ae886715c42fc8433045e) (ReplayFast.packedGroup 6 0x9a42394a1d8a22332a50cc67d0d022dea4f1c9e32a41284606d826f0692070c1a749258b5e249226bc4d71a56151458a4a0f94e6189454d4a0d8cde43722d8c5b126260f2c68d49e79a22146c67e47a98f52271428789e692c70f2c69f420384060aa21c0c38112c5282e3408326941334dc6df8f72940b393c1248e5093bb187c5d142c784960b1a4b4d02702ce3e622e5d3770992039478a45c78b8e17242e590628b8f40842e3902c925f24bc7e38e8d049e3fe2497d0191e8a3faa494c92f049e24a2497cf5102c63e7246ccfe51dfe09ec808438191b2093c1c048d9a0723b8482548b18196036c0ee48aba3ee077241ac039006e000a3f2c62b22891d66317939689af153c2a08b1c83df07bc3f2421da1860b8c1f4862b200631fc02a8001043a02a406680f7088e443a105c4d704162bfa191c3230aa21d62407c80f0aa2150c563480f958615145f047938f2615442a18af68f27330c2a28af48edb1db456c854115ad1db62a7854518851c9e6418ae90a862bb237fcb0d16b11bf63578b232a5d193ea2e8834826731cc63a8c77026631c2304cacd026e2fc22ebcab7026e2e222d5c695108a211c40685d68b4b1acc3a345718d661d12290c01f088d135e3108b0a89ab0c147d64461901e28e222ed2b90e890b0e97d8bbd25760b0c5f143ef9a82151458f43a58a922c5a1c0ceab1d6a185474e43678c462efa1b1ca4b0e890c8e56a854315b10c06263884a85d32b8c2a28c5882af0d9c0ab8322851315443a342699396109a0bec6af0b0e16ac92386f882931abc2c39164817702ec0a48aa282171b84986878f07be2c0c25a9145099a160447290bb182502ee05d810b1d9d04a634086af0e89042e08585af0175042e05d814902161a0400a8695108a1e0428692f70246243c524410b817604a40a48269002a1a0434a88450f021abc286817d0216188c3a3930d0246243c55a8a0484d3052409480bb002a0a2460d810b802a1a0434a88470cda2f940858a6d0bd62a12085c6810d2a211c336810b147617ac51f417d944e042c518412982fa02ec00a814904d20ba480486810d2a21143c0830524ea243c104810b118e18b4094881b14fd04a6504880309aa321c507410b8d021a544228781121e49d402288430f160c144cd88250d5e19b430f858725f64d1c106810b23de20e409489d3074a4432174c6810a1a00543368695108a0ba450294e91a3e28ea174c681002a1a54422880d0a1a0c14826812309ee0f0c4d788b50a1a28344e98d1f14d909a60a4868f02fa1a0405d80150d2a21143c08289141629fc40d8268845f187c3108a6c82fb02ec117814902fa16ba085c0450d2a211441286af0cda161c97d9347041a20e408583a524a2494a134c51b148105f634080150d2a213c3d788430f1621143c98781101a211c286866d14920d741829495121e3a6410481230c1213c427b83c3135e2a6c31683ef070205f452a8a570c4217aa0bec7ef0cd205f4134822b288a3b6a144d5350d021a544228781101a1434487812309ee193c1f28c2e845f299c0a4c5190177052465e8149002a1a0434988450f0202ec510822f060228ca117c1490176299451080150d021a4c421878b108a1e041178a5d06c60ba4635422f829202ec5328a21045e284400a86810d2621143c0828914fa206c635428986aa19e40a480bb14ca288411780150d021a4c422878118d605644ee862d2486052405d8a651442077c117c22f28a62972117c0150d021a4c421878b108a1e041178c6b14fa0d7400a86810d2621143c0949502b22ca410486770c5a490c5488a870d62130c9748d9f125d08be1ae88ab002a31aca4a890f05d20564104812306c22a649a2900307de25a413487a0817708bc0a480150d021a4c4228781017631aa117c22f002a1a0434988450f020524635943d05122df483f8b88851300543408693108a1e040a48c6b292a0824144890f0246430c11788470cda4ae4230907f18210a2611780150d021a4c4228781029231ac1448ba120fe302a117c14918d600543408693108a1e040a4943d1a7600543408693108a1e0422e80150d021a4c4228781045e213c3d78e99108e052433693b109ae056468b85eb1a99135e11780150d021a4c4228781109e1ebc74c81492762211c336846196fe17ac5c94301a0fe31aa117c14919e5056610994948293052452981590292320400a8b61179e1a64a54884e82b3005411781590292308c34c884f0f5e213439c8af116c20e14096941104aa05c20acc22f029200540ac8c230d32213439c8b61192e04d4570817082b305640a483010c421182180c15902920c04230d46919110c0600a8699108e052433685eb1945056600a814916c2308c0ac8cb2845f052464041598b0e187c109907c829308bc0ac8149002a1a0434988450f0219b450994e914e60c0453f881b14910c065248301121e082409190c2845f00540ac81df0d1e0cc43408693108a1e04290829b121e313437f8ae282b305640a480150d021a4c4228781144608bc51a907f149108be33b86810d26213c3d788450f020d743169243045d0ba634094950dfa0924a9b422f9526299c3578a491d3229cc31090f082b30ba40ac80150d021a4c4228781045e118400a86810d26213c3d78b4f23862efa230d43d171641fc5f9422f845e)) (q (ReplayFast.packedGroup 6 0x15641628b5f0d5e1682162cab10ab22c5c3a34129845a4ec41448129161a08b41448c6b0d5e53849d885a0825308b49d88d0b196604a46b84289851208b41628ab10ae22d3c2de8b6708c219fc34a8745108a210c3c98ab30b0e28349a344618cda2dbc3a3883d197a2d542308b568b7b2d3c347837317be23143198b9516c22e045d4858729d915c65588b4d0b7a2d6c40786810ae22d92162c22d120a0b1430b867f0d2a21141098781235628545864617920a0ddc1628c270cfe0c8c3a243778c4a30fa162c90505121a3c1168741058a4ec4319861704260ddc3088b1486ef0dcc5ef83768c2f0c8c635858718b2426c26386170ff214d24d0c1d901c12416116828918ca203c33f93b11f6617ec3a248c586b21b8c36d855d0abe27544d0480f8d1e0dcc3a08bdf058a18cc68c8cb31a9e35c4a7685891ade0dde3798f3d07a10b161b98bdf0dc60b1436d83770aba27522d2d441167d0a26584822d159e2f941448b192882203c59885a5165d0a261168be5159e23145a28b4316922aac3598288918b23143468acf0d1e2c243718bbf042231645108c2915c605d41978fcc918b08b45f28acf1612231458e944116622cec59a8aa90d6615444824b1d918a2c661168be5161a2c22462c22d17ca2b3c58c8b5d168a2d2455586b311892c66347822d0c222c245df8211162b0cbc8034b0b860a0c1c5a94acf8d1e2b3a584c22d17ca1a3c5678fb30bf61682583c747175e1fb2567c35306e613f43a091f9030e00b400d802f26161e823a0c32f0e812a462c3861f20f928361e1891093b34ec43a242ed85da28343a24927924e30324e9c35b13430cbc1ce431186223bc24c8c01d0485200e1078ff4813703a404d46918d661abc666420b8cda1a54105874489e719945bb84f48867006c0a08f5e85bf3d2c7ae82551cb908b605d913d09e608b43488803002a10cc04e82df0c9e54bc28695351c92048c97b49578c9e20aa465c6e31f4d200e5918cbc8d2313cc64b8691184513ce27984331005211e5c58ba917022e54261952c90071a0400a8a2d0dfb16fc3be87448c1716fc3a245eba5722d9c80d87448adf104c20b858089e70054279856f0bd61434340899125ed17ae219822d0ade13cc00a85eb0eee549c1f2822316ee4d122f5c6810d26211c58c809d21ae4ae43368c07271a2fa22b7c0bb227a13cc00a84330ade423c58c456f886615bc95c8681002a435c193cbf3064e301a2b7c22d13b202ea279c4332a6a30fc340843318d6292c63586af20b2317a219c22d03ae02ea1d2c13713424f8c349422d845a005464d83a5192e308c57881370cfe10cc34988450f021f8458443a5845a326c00a83a51a7615bc09444d58f1a2a421d2c681002a0e9434a88450f022e7c40d905c874b13546358681045a326c05d80150cda0e9431688032136316463484c30b12144434988450fea2c2a1d2c4d518d602ec1168c9b074a1a0400a866d0a221a4c4228b150c160f0c2f544d5845a326c1d2801509a90e961d28b2a89ab1a0426a445d826e39221d2c01502510d8e5f9881b159d08b6116801508ba0f941b1860b0a2a0e921b1c6810dfa0f94116850d08ba005434a88450f020d8c27986810d2a21143c0907f2572203c9be874486c71a0400a94e118d6232c1b146fd845a14341f2860b08ba00545ae8695108a2d3c4ab878107ca005458e84f384461994279422d88ba00541168b730dfa32f2116c68113a608b43578b0705e254ba4e9d4e118d61abc525952e92af2d5455689d316bd182e3058956963b1a0495c85590e8a2c5e35886af17250e963368c85162e32ac34a862107492c66340913f20fd2c5e33e86811951117600a83e5126e19fc87a8665145a088c22e4b09921e0c5ca128c96960f2c8c3108305160e48245394a0b98d6313462f8c230d5e282a2f5cc3f18b22c24a9f92ac874b211c2f588450d5e53a41d2882a962b1fd46348c591846426c2c484c7161714d439f8c2896134ae45df909b29212c162af80e09607139c5674b01aa2232f256ecadd17592bfe4ac847a93bb27745d44005811e04940458004874f48942108474863318cc18c4005800a21ec1d34af7805200ac2cd4af58c56500a324c649207d2bb624c84970db52ba655d8b83012a2d02570d00d1d2a09247514add9db233d2473c8e7030d2b662f180ac95af055464b4ad5895654ba14ec055053916fe2df8b8e94332864a974ab195622e8a566c6e306ea4b1a50cca190e892b1e68d86251add2b0e5618b1d0a862c22561c5510a8a34221e3c3c70585296628a8a588243199c090410b8a4a042a3e9c4c10a1e1f4a55fc7df0f160c9255ac62519112ac63128b80952313fc1924a678d0e1a0c65d4a65917654ea52ed08f19d1295e59f86291701192628a947a8b7f14fc2a48b7885e71a543a288450d6219243598fb3101a33241798cc286ef1b8c06d80dd06ee3d8a1f7c5bf07dd2956371838b21961b62521d2031059290635886b314ad27166bd861f1ae911e677884788f5327143d4897c93b7276c3e74a3fa5ae18fa4b1c9631a4528f624f86d494772fd467f809516291c8639082290dad28e60de86d8944306240e181c50db111ce6af86251a21047663f8053023a02a423980cd2865082e5828b01108a211c1054a1f876645c2506c643141917462c285d084d3) (q (ReplayFast.packedGroup 6 0x25641ef81d313a205bc098847482df0a4c51e41318182035c33c828d0dc609ac0e9820513a2334c33f83630d32213439c8843108a07340b0838b1196187426984490cde028c0d1847108d613d400084bf03ce0f0436984a302620c042c38a91021220e40b7831310fd0f0606080d7051a068c465847109ee028c33c86e304d6081400081e709ea12fc2358cd303a627440e6867f06c61a64421884502c208a41c583610c3a134c224943109420c9c18090410212108c736430199a631ac39183010c0e14fc5fd41098d322114412880d0cde161c54889af25f620e40248109221a0e8c1d0905a86c71a3c52c90450c9223f4a9a432790861e2c422878117ae1c8c22e85eb1845035e060828d06b61b8c193862f05aa4e0ca05865d01ae1b8c1ad837312ce12e4a918d9d0dad035e1ad86e30c5e502c9c18e53130a035c1d543278dc60f04060835b0d1e1674197836328161d0c9b2832686c703042ce828d078218740a8832786c61a3c197822106b6229c371852d1c4241c4308868d1ca61c8465f867f064d146e06f829317761b6a26fc4a109461b6a262c0ef01d63ab222ec72314910f2620b841d1cdd0d8e34789072882445a1a0c32f1c450a36060835b0d1e1674063821904124eec37183c1051a0d0433c82a51ff61a64548884518d617d40918f5e8683031c10483c106820d8c88b428d8dc60d6c1b989d3051a3b2c9e5834d0cc6071469843418d3221143c080c704120d0440686410ca10d061a080c68783075c06043638bfe23a21a7c03128190d061048699108a20347538c6a85db0f041a740d783ee035a161c413083a13ba10cc221018d030605d80150181083625a83df278e24dc76a90fb22ae11d2060c2ed041a18bc060867921cd0836060820d0432175c30f86af288215fc2d542198182042c176420d8bae19fc30f86af05d21d12060c5d709be0d041b185710182161c30f86af041a1a0491688c30e8d083630f86af0d1e323c33e8aea818309d419a85870c3e1abc17684490cde117434083050d2a42949a388451086086410683c9104a20e43c592fb098613144cd86f105861da43e584390182122c8e2861888bb161c30f86af155e1174577851b0b4e41f21a0c4df06a60bb4374837329560d8c1a0952310ca157c2ae89a08cfb1bfc5b644df8bae15c433e869f09be24b45c5469f8c3e1abc34f8b0d16ad1a7e2a7845c8cfb15c42eb867d1626137e340861f0d5e1d1c7bb84df268d19f6573830712ba169e1098aac8ae3175c30f86af0da10d8e2eb861f0d5e167433e94410ae21a64422878106c6169a33ec59d0ae219f22ebc69f0bae19e416a82ec8baf31ac65e868124ea3ddc10985d68da31db42d0469f8b3a31ac9b29441161a2cf2180cc03178e0c045fb4609997a182434f467d8eda1a646268c59108a130c3f0829b09c5196e1ac86e90cb624da323c6470a7e15145904647a226351a322c4371751190e01781868c8349d455a42ed8c8218041768b808c831904305820924ea182c1048ab511d119061768c3e8c2f0dfc05d42ed802a0bb22dec30718f50bb62de85510c4a182c10482ec8b7b0054571860b041253aa272c3cb09c916ae2d585bd1f2e54ba305c0c7017516ae33685ab0c8619049bf43018b0a0c02303cd27259219f45e545ff8c4a279a1bbc37718c917ae1858c288b7b3924320864d209915c648d8fe9288240222acc1350c89118635b898c84630d74118405f899a017a219cf031e110cf623a8d1485ef19cca1542f58d624a12179c06306790b1634685fe851315146e5406980a601a211ec3a31119008e029802281b319cc06c413381d608f2094ca030c4e231a063c2c506e64d2416282f30da204cc00a812906b61a3c4a282890c760cbc06342f3858a0dcc9a4822d002a04a409982c506e6074c1b0835b0dc625144e893b105121bcc4f884a105e60bdc115867f05e90bdea1685f10cca217c9c9903685eb1a54421878b05ea30eca9b864e85eb334c2d042f38cfe08b400a812906b604cc4a282c506e6074c4e882890de633e49d882f285130b141b9822d002a04a466993b10d1e184442481d7065e4bf414442c5802a04a437182c503ae0bd4303863b21950bd6347822d002a04a409986e313a60bdc17a82c508c2334c0eb93b106b618444b593070cf61bf4219867b19f22972230c68f002a04a409986e313a60bdc162835b17be1184346832f0bfd11863478015025204cc37189d305ea0b141ad863f260e129432b93cb0522439a162c22d2762005409486e30dae19ec0eb846119a6182c230822d002a04a4099868f0dc6274c0eb86d70d1a4ef430882f706b60b14219d459054610cc19790c511ed0b1600a82c488c3005409481330d1e1b8c4e981d70dae19ec3318ec90522232c67c8695108a1fd4423822d002a1a3c37186d70d1a04a44e981330cc63b2414881d711960b1667c93b11432282c5868a4e826708b400a81290d1e2f941628631119611841b981d7026617ac323868116b111861ad86e30d1e274c9b6920b1ef21a3419786ec826718c44658cf919a62f9400a84610d0204cc5838a0a88c333e45f282f2858b08b400a81290c62232c2308cf90d1e0b141b98cd317ca2b52230c01503ae04a2162c35b0dc6274c36b91f92416195c921897e851316fc5ae8744825308b414481291562) (ReplayFast.packedGroup 6 0x408c4d5901e819303e474980e3204e25a40b48f4f019245b2071c021019a15d4865402181fe409406680c9019640a424180210aca409c07c888501fa3a4c77f901301e24084136840b01fe4094071933111e909b601080f12042032406580cd01fe409481488851dfe15948138457128103c606480cb019a03fc8129029110a3bfc0789023057a032406580cd110a3bfc07e90130136032406580cd01fe40944428eff01f23a4c24180e312462102078c0ff204a03f480980c9019603344428eff01f23a4c24183a9089a03c4771870f0f62155421c40f18196026e13a827f04f23f949629010804303fc81290290906008481080f31dfe03e407e8e93202600dc0789023089a09b404d82e11fad03c607c8e93006e03f480980f101fe409424180e305ae12a47eb87d718ae1c44420827504f2217216bc0ff204a033415ec44908ae3e2c80f40f582be3e62078d02d139a020c03380ff204a120c07182bd13921f54404849b036a14da04fce9318ae50dc7f2402181fe409481484830c0a008481183b70f923bfc07880f51d26404c15e82b7133640b480887d9057e1c1c04f846905ae407c62b80be8f9340a407f902509061f2438c87dd133627323e4d0290c0a1f2407c8e928f93008481180ff204a120c4e683b7057a266c81687d9057e1c1c2248a4505c22102010c0ff204a120c4d387d90fae1c1c3e487110042273607e9012804303fc81282bb056e407480880f31dfe008480f840111ea26be2018e9280434cbc7e08533031e00847e848f591ea29124d3c0ff204a038c254844d1dfe03d491c90128c0b18144d0c0f31dfd266e07f92392049181607f90252052120c07180830c0a3e6403181b510121f54254898f889211344acc43f2045181607f90252052120c07180cd0196031407c86051d26404c030895909364a7c7e84959806e03fc81280e30e061f5403c84a911ea115c200901e84db3a4c01b80612026020c07f90250906038c065844d013612a47eb827504f21f5462b9011093601fc1368fd1068e40724a0c3ff203d24fe500908104ea09e47f2885d85ae404229bcfd1253e3e62268cdbd0d910f6e33a86df10410f268a88f7109a10f06373860f10b9030e149887901850ef619783c0875b3d2c72e824b1ea508c631682310cee0d7492142318a6e3f541d684470a6e0eb4316802f003e25041ed83bd127e078c1e480db21ca08c229bc67705a90eb61f0929a83db130c09b82f6808b0c14358867325da1aec42a913500da0eb43c49127062a14dc0f680451a91060e0c180e1030e099ca8340a38c5e256405189a6931b131c47d445d8a9604b422e89168c5318a4339883c93132054182948c87d7145c1f5497f918e04c42cb49678bb60b6c9b046818d0224ba4a1c52b1d81246e2958a1b096a276a25cc66f0971241e00e927c920b33040008cb287af0f5c5e048f38442377c474cc1f11d22f24a7c8bc091d32e945e48c0e918b0d6c33b86e324811d1635d94cd0e89230e18282331dea41fa28ec547026a14742b5887f8f021f8443f488d825a450243fc3170ca6536a2f5c5eb19e108f611e8a9a86bf06941af485f935642e42c04835906a01da38fc0670112121c38f484d88ae207638987b723320e8417383cf0b8a2072423c6bf08f520ee5f79385188d203e04e827090033ac42998e788ff335546528233172d1f2e37492de8f2719cc83c476d8a4a4c323b4c4b51921174e2fe85850ba51d1e23f844b10c11d061a2932683f723840fd46818d021d043a3824915c2140473147479d1214047304741a01a095412790148e7306f40df94508e4705a476186ff82ce3caa1ddc3bb13111a0634085011f2220ec73346fd9eae3a7c0b18fa28de3037c90246d198b6313c0b481651cd51b068df875c8553273c9de82a88d3f28440c394f48d032b847fb467d929e1f6a338c84912d644aa328c491091e417a320c6c1035206e44e64607a18608b22ffca9d146d17d6810848d205117ae5d182e5181917860eb84aa8baf28fca4c45ab9ab232c489545a78cea1b7c85a457f87ca24da2b8c0552985146e83b84f2898b090447085e0897319c43398c4688bb447c0cc43eba38e20044a143d797ea04dc56843c1a41e0e721b1c21328690c9e1728bbe86270c4c8c18b3e8627084410b8b4e847b08f450b8213144d0c06671911b02b90be61568556858b017c4c783eb028213da103c20709dd0a363638c7e847b085ca73422b87ae23ca114c78f1cca4c32098c0010175028e05194008243472c5224001802a000206bd45b2295000614680d70cf20b5406081d70002030406b8679051a1b8c135820502421a3406b828d018219e4371826b040a0004090866103a6073434783df0262274c0b7cf7912fd04c6576851b08ea068c27a412186b61b8c36c86d70dda129452a40018182074c06b8679051a1b8c135820513a20d6c11482f907160dd41b081cd119605841b181310d1a0b145fe816f2862334c250867f000204261ef847480031a3434c88430f16211426980c10892028c0d1819d08e2048427a84f7000217dc2f684bf03ce08ac2118e6d047a042463587232a6e2f3211ecf611eb23d547b38f651ede131411e413181ae19e4060828d0dc609ac1b1869906c20f7c098866109ea048c193413181820734146837501ae19e4371826b040a)))) (q (q (ReplayFast.packedGroup 6 0x23d4522901311de1b0493680b50ab6073480e8fd1058202e40cd902d1e9e0c7c0b18102817b004c77f807f1d2600dc0728007204a008438187050f7a1c4498f8099205a112424c84bc816b049481080131dfe01fc74980e50106001c81286c124da073480e80b9035e40b42e382c91da101fe0039025083e001c812807f0aee40a48138409013f13ec810407f80fe46bc7a74097828e050c08a84ee80ff048c81381651f32432401081bb1d72004c94f81a88027025c0d18f4f00263a4c0b18f9902d2409c003902517da07240dd808b00fe02e41c7839b0db501fe0039025012e068c7a780131d2605a481384052042104480f83a1083a40ac0b18f99039217d40ce8fd1036206ec01c8085020e022c80988df01d621d426488a5056a270c2e340138026025c0d18f4f000e40940108415083e108427b902702ca3e640dd807e8027025c0d18f4f000e40942bd902702d2004a04bc007204a00849128e93012e07742bd902712d205a40678f4e812f48947498061000e40944f6901f035606e40df81bd03763f44814901d1f3202140b18f4f05420fd4809844908ce03ac15d90230746122438e85e6802748947494007812e001c0108de9029a0af41478e93036a008404b814d057a076c00980b5017a1ba41bf8de9000e0a3c13a9397054a0a8c8098c571a02027a15ec007244a06ec7cc80971d2625a40b18f4f052b14940a34013829a025c00380211bd207441478e93002606d68ab94c31e9e006c0b1815d1f31004e6f48021000e025c0a681d1051e3a4c07686e906fe004c810848100ce0a949cb8fe505320a8c0da428fa5421d6437d414d80264084010809703ba06ec7cc81bf0a0e40a204bc00703463d3c0a68096836306c40e4902884e30dfc74980ed010a37a4138812b251240748099173057640449bb88df18ae16dc14a427180ae00848f884711fca4d9c98c8299036b404c62b89fd2021053691280068027001c9128012819f014c87b4013800e025c7a7915700a6068c1fa8e930026008406781bb2326079432d81dc819f001c04b8f4f07ea455c317827503463a4c009901f007a03b403080211bd23e644b49237081640a424181b5272e06e40de8fd1203a0214067901311be3fca067d19f051e23dc1609552812f025c7494013800e00846f480131e9e025e0b1811080270fd40d1915708e24e5c0dd839112d1001e77f800703723f440a6923b1f32004c80f8e9312d2058c7a784ed021a06f480e8097019e038c03180e9028e063c0e69173002e40420a6c013203e00840284007a4763e64009901f000e409c4b48e9308063aba003c013203e025c91d8f9900c63bfc07480211bd2106474981631e9e016c936901d029a076c3ae806b031e06942ba857d1fa21b24814810d0906001c8b9902320220ec41658291126609c20a6c013203e48ec7cc84191d26058c7a784ed00b60af40eb814c857b025c1cd923b1f3237a40108013203e106474981631e9e49b480e81b300c63bfc07481dd031e066c8598fd1021a0af4814848322e640441658291101d0af6074808300420ffc810848122e640441658065052640b481182c90eaa4cea04bc013203e00840288e930196025c088d23b1f31025e088818f1dfe0084009901f00a23a4c01b901301d2058c7a7805b082e237c8e987050e2248c443380971fca404413a91d6846f043c7c441118042004c80f80511d2604448158417204e25a40b48f4f021e3602088c0210026407c02890130026407c77f8083094e00847498a77006e474c088870d246e0ffc3ee85f52472158c0ee81ab037a172c15d901c82233a4c065d02712d205a40af8f4e80ff078c84786ad0725010607489230131004e77f84570786129c009804100fe034493680cb237901fe0718e9300c2115c936807f04ea4a5c38c87dd10c2158c3608397073609d494b870f203a038c6f4811105820a443644111a03a03a4041811080ff49b480e80e31d2601840748083004201fc0c78fc10e1e0bf415a8111901206cc081c1af0a6d01fe936901d01c63a4c030845701d2020c01081030faa0bf415a880900fe06cc0d790291f3207c47e8410390c2158c45540cba03a0234047809117be3f448088475066e25ea020c0131d263bfc80980cb0f6e004c74990131dfe0104065c4570e261f64420908127b209d413c8fe510ba40b2020d0131d26018422b8043010646643838a4511ea4a9c62b825500823d3c02c80cb020640840af840b12d1040e7a783a109020fdc4cb83cf0d06134c2c2814502be16b40cd8f9910323f440d688710ba1032e7a780610206043c0888f9912d23f440d68871081640841d0848107ee265c1e786830b1617442d68818808305a40b190271f320104205902080830e841e7859d2776477a009ceff08ae010c06580190036013c0268fe51e9e0af481585a9046e404c97e908100821c4c0098752846f115c02180e305ae08dc81087b7081a0f4c26e9026846f115c07487130fb23f04254818f0322158c11b8fd085af0fcc3d985c7137240a428391df1f310af6211840f204e4e64810426d8e6e05c2071c485090640b44dc90288197008486240c988ae1cca062c45727be3f0204dc40d204100864d080e3018a033401080cb1146404c07c8e930192026c50040f188fe408a071c02101fe4094224844d08ae) (ReplayFast.packedGroup 6 0x3bfc03b810f0e06063c0c8879b1fa213fc74781e11f320ad41bf812b253a407419a81b706d900fe25a902709f610fc810401180263d3c05e801100263d3c01f800700d2026c749810f16961a84224870504ea459c09d84d300fe01f411385b7085901fe0098f4f007e001c04c809b00fe3a4a03ec2750126008403e934d11b1026e9b98010813301a481280e900263d3c01f80072046113404c87130e5204ec0098f4f007e40948139023089a03a404c87190fba11fc28784a880d340940098f4f007e001c04d8e9300d2408c226810e80d3026c7498011204a03a40098f4f007e024c0038835021e1c343ee844907fe40841d880690369026e20c8011a04a407c003927b1d26004c7a7803f0022409c020809a817b0414083853680233f04389872901d213749298011019101fe745810e8083120422b804080d303a424084ad0a0e3e648ef811700d101f67498fe5000e404c62b8c0480d3115c80f844900263d3c7e88191000e00842b180511d261a8413a81bb002600840ae8eb903ba006c056405ba172407a009c0f5028a409c0098069204a13fc02d406981963a4c03480e3204201f480f8de9021a12147e1902c80d301f480f8145017a004c0108de902f240a42bc81bf0aee409403f91af1d26033c0868eff090a54141b8902d054a01945cc820700d105e60a281da81e31404813407d80fa4084071c1450356409a03ec9af00fa0ff4812407d80fa3bfc4c780cf800e2d2c38687dd0e0a1c4407280130ac612a4242847f205a408c048893f01c6404a03ec0bd000e27b481284031d2603b406787d90e0e49a403e8fe5233e03c2067c0bd13da409401083710026158c07680ce828b004c05e8294821b02f40098563000e01fca5a91f510c102f605e82a081e3100446f40cf889211a407884a8817b46bc05e901f031e004c07a80cf0aee15ec0ed9028819f3a4c2b180cf2049040e0d680070e5e1cf4404917b26660ad41b4833506fa4072067c03701ca001c0878b4b0892113438690230fba3e2c23e84ac817b02f407281b0817b063c0098563017a409c067841f081a409481084810189033e0c780071d2649ec2bd9024817b03d428084ff204240a40cd83c30126004c05e857721f211d205ecfd1021a06b400981d70086063c0038de91bce37ac05e80990e261c3c398873d22f605e4999843f034a408c9218a610a5e18741da40bd88a2256202dc5772051004e003802100b60a3c80f80130206063c05e844908ce3bfc021810f1d26107c2048831019e409a087cb4b01ca49da05ec05b017a004e147901f00b6004c0109023057a043c4188e9303ca409c20e902b03420514029805905ae3bfa0d0c28f203e008415e88311d2600f48118007031e068477f8b4b01ca114493b41a1857a043c8f190292046001c0d08fd10a662a220f2c1e51dfe004c15e81f303ca0a820f9c10f13c10796160902b0042004c15e8831051e3a4c80f90230746001c0f980e508a2063c43585a91fca01640f242c1857a016c203902109f640a424b90e8857b016c7cc82bd083a101c757902680e706e403942bd85820af481342d79fca23dc2d485688583004c450852c857b1434009885709550a8e749800700f62d2c46f88f7233e3bfa150c1a31dfd0a3e02d841107fa409c810828f0a023e62147c01310ed08de25280e080b7016c8138013234212aa0edc4ff204d01fe010844908ae0dc477f405ba04a004c010807f203e016c20c83ff2042076c91b81e52052141c7cc41dba04a3a4c0769021000e063c0d18eff006e2d2c382871101324cec2249023046e3e6428389ab205101fe03f81b1a35e3a4a03fc013028e001c0c781a300fd040e009814680ff49ec77f401380fe409c00990250206076c80f81b1000e103c74994b50e1a1f7408a87472046272c21f85d9089240b4242886083b7040c03f9027080206c20dac45b2051053624185651339040e815812500fe409c0099025000e0084081814d036a100c8d081db07f20a3c2b29029037e078c75c868d1ce10a3e7fd8a9483b7409c3e789db01ba40a48b680b4836b01fc81381b1a04206ae27d8501205247947cc414da04e4094003901f084a10fc811844b14d604562b290ff2051040e815812500fe409c00980070f1e0f7c2e1904f0cc21fbc80f842f0d56025c737864902063f9485481f72026404413c80231dfd040e2d48c2f0bfd01fe009902509a6008427684eb203e01fc2248103231e3a4a081c0071bd203b401e94b50e0a1c343da87dd132e0f341e99021073e0e8c2059023205602444e591a50b5240b47f28fc30bca21f203fc01300fe4092065c021231d01fe276901f0196115c03f40cb800e29ca05cd4b508960e8c75d87048027004c05c80cb204e008427784bd12121254067ceaf1f31032e0658013083a14a48159023000e005453a8aa5086e2a2a065c013017b008424984bc8173004c01083fd204213b481384fb2052125c25e407f87ea3bfa009c07f002502d627f8f9880ff11242698007083e13b4749901f007a101481089970f761c345a580771dfe03ac15090128027057c7cc9027219a13fc814400780fe3a4c0658007204a00842bd801303ba48dc0dd90291f32101428390208027001c8128411203e101481083a1083a40ac092818f0af6004c77f807f1d2603940418021017a)) (q (ReplayFast.packedGroup 6 0x2e54798854503260e540b9817506962da20ddc66d0e8906d6186903483634eec0c341ad97d632ba0d5c8ed19ad06462c488d681cf18849c44047842e161c311830704c246ac89b8f9f0f0a1dfc023877310521e4447882870c32186c92d80e703221144164848b035e1f020d3cf9b11b63f820d2c3df096a08348ab8846834350f462987870c961f9ca6d417991061934a5041539ece1a8c7be414f9a5e278c2ac40e98f020562062c0e9018905360ce8636827b14a46ad813d0a1a051629f9462827b14942948d6c827734744f2412b825614a4553412b94a6143433f81311536005434988450f0204ac5244139a5e208b2095c90f28d6049e10481230c0d04665468a5b14da15243f64117a3420e2ca2841158b86396431588c507d216cc27b8eeb012d04461f288b50a4a016404b410d896a11ec9128268820f1a1c0f64105805200644a2821e8207171c43440f5975e2d0c597821716b503c62a783a481c7099c05140cf837e0772065c6f90b3e1382064c15f121213d205ec15f1212046205cd09507d20b8c27940b58b2e438204dc12f025a306204ccc2304662d3a03fc01518d601fc6148099189a3164261866d016a292c04d8ae302ea19fc34a88450fea4adc309873f184502d604c8c4d18b2150435885a080ff31ac04c807f222e317c00a8c4d18b21a6442287e11b8e02d405c809b053502e603f8c590132313488b80150d3221142a086b1278102d604c807f222e005434c88450fea02ec6268c590a82130c84d853480ff02ec03f867706a61ba4920909b149602646268c590a82130c358866d10aa449c29a40a9802a4d1a04cc96d18b2026461f85430d6219fc82e8ce8813301fc31580a9002a25b433f869310861e2c5248099118a040461a8c29105a308a054c96d0cfe005405493e10d2502a6174821d02460fa43158ae305f231fc0498198813f19fc00a895f282a129c218910e813731ac9ed823106cd026637180ba80ff04c4632407d8466001a009d20b002501de0759321007647ca033d35f1d6900fe0aa88c2804308840108c0d18ca0ccc033402180ee00fc1898021177e49d45e74021807e01dc03e831304420bec03f8c35064e008203fc03f00ee510203ec5a5169d01de01f8221124e4c5c195914300ce1804a5380698a32288a033c2fb0bd6200c5d1403f85f62b7411088e900430ccc7fa40138dc60bf44e889fa80232c2c18b4009848a1a343e6400780d21124010901f00220ff481280092046113477f88b300ae001c0338e9300263d3c01c80ed00ee1c148b3818f112e3f44083813b0e1a1f7423f803f204e143c2564069800e019c74980131e9e00e40088021203e0ff481280ed00ee1c343ee8009122a408a010c03f204e004c7a780671d2600e400880092046001c6f483a309ba02e48128495080e40ac0a98fe500421c145a5807b05463bfc46f81a7250e0a7491f846e8043004c7a7803f204e137400380671d26002481183a3002200e405c9025080e40ac0a98fe500421ed48b383cd0892114477f9485031e06740349252807f019c74980110012408c003840507fe409401f901e80cf0044201807d204e019c81280110012408c0098f4f000e407c02383a3089613741e687b90fe2103c81580150a46158c08a407d881a0042033c409002348ec81080211f32019c28385012052409c91b818f244a3bfc20f801080cf3a4c0338f992042141c81480131e9e00e400490232042121c00390cd204a03b49988076807f52d4076803e80cf3e6481080210892019c81285072052125c03f4067889200248119021089a112c77f901f00ae22cc44b818f1fa2019c0768e93083203c2033c1ad00263d3c08280092046408424380670112001c28385012052409c0df84191d2600e403b827102061c0a034c1071fa1016e0f58eb6807f1c343ee89a4801301f4088803f0a0e0024814403f807e01a4814805b1dfe409c27f8098807f01a4814805b1dfe409c218803f204a247404f4099a2de3e62034cd0f00b63bfc03480a708d600846f490bc80d3004c7a7902700b63bfc6878469203e13740238467204a13dc22480691fa2041c0038021013202a40c792530e5a1eec1e9859d0442004c02d8eff1a1e11a427b901f00423d3c0348fd1020e11242339025013202a40c78007204e494c3958709296a3a4c02384dd0e5a1eec093902107a63f942d4840f205502660098f4f204e13740238007009601547498fe5296a1c143da916707a62cdc09e407f8aee12f2034d02700d23e64280807da1f24082034c0692052045c8f1406980b63bfc0ce807d00b63bfc2188069204a00fc81380131e9e4a84234901f09ee1374589407d80d24094813818f086200fc03e80b4807f3a4c076803e80d3008402d8eff08ce124c0a7805b033a3bfa02dd02700263d3c04c8e9301ca01a47e881910272016c0084069813210c40349029219a10c404c8069205243e48108011031e07c403f4099a1f2408481380131e9e001c04c84150842407c81584dd013613ec814409b929e1ab427b80151501026681080131e9e00440c781911fa201f403fcf990a0e40a49ea802f21b101f60f890d325ea4322034ce9301ca00fe813902300263d3c7498039000e00fc0a69024807f409c7498021092600fc25e849300263d3c01c8007004237a4224846708ca) (q (ReplayFast.packedGroup 6 0x54054829525ee0824091896d06361e244278bb8815302a42a18d188153047408680c1183607bc00a867f021a08040548695108a2034336850d108605f428c880d1d4e01241e18587104a0aa4524889914d22444184844f078d080628c8a8683df043400a81ef0a322a120f7c67f0d2a21143c0850d052a082497b8123063625b2086c9530a86150467e81ef023a14347f4862b07c250a408641ef8d5200540f784d90cfe4d1a0f7c1ef0b0e030435c8015040219fc34a80a9214a21141e18209104a0f8a100c01517e6510403f40c181820802103c51915110806286851104021514694854521ea0af46a74201962643d415e8b24823b191c08e850d0a32278c00a8a830a8619fc34a8a6b108a017c1ef930d0f023a140918a49013a047e8d68cd6823b1a3c29f88e280c70be408e405180a21a2430880510d12195c3b686e104360c040eb90b5004101463b684b508921b842b18201023e19743338ce300a21b6436a8a1b040e49b419782dd043618447ef90491f7241b483a84c501de018c241800709520ae424d87d480a312d42ae857500a218440f282c903b20ca2164c4b50aba15d4028861103ca0b24166831f08ea47ac213925f003e530c0eb8328863f047c25a855d040215d43708051059218440f293d70eda100419386c70c5e0c7c06888a722fa3e4a18fc2210cba199c67183291ca60c7a193c65d064e490a166c9cb059a109a164c2710a424312028c7cf244a03e4028908517cd047e08f82c903ca0c9e1ca83288593047c3b6821b0c220c0436286c706ba42ac010411f8eda047c164924304361844317802103ae0c06197897f1ed90b2608f821b0c220d02100c6e10abe28e208fc76d096a1b8433a81e5112614ac50d943b07761574317811f0cd62bdca198271084e0ecc1648201065208840eb8336823f50ec31782210cea12d4370852b11ca0c0450d889307761db4332952b11c243ec2d58271084e11c450f811f03520c9c19bce5300220a6c185432784e218bc2858221063f1a040084317861a0c5c18f824f02d21bfa18fc90b066e39f42808e5e862f1bf449483371d010c361868e731d490c36437892885d30c2c39182e902ca21ca185c951140a09541278f3e85d31c8c73942e18c1e228216bc5170acd0b2633a860f0b3619aa160c305232e243a0a6c14d033a3daa15ec3e9043a396402c8096856b10f422042a9a8aa0042152c0150d290a862c28159042617f44984097812e13da14ec80b102e174a14ace5904590a3e31285490e490a0e62b801082a73afc7e2816302a507ae31387ec83b714ac85841938c1e1bbc911828e82af197c793401196c2004414e8ab8808b2d3c0228123052a011409181db173a1e1c3f3815726222e2a0abc0450246004455c81db173a152c3c3874f03260664403877f224e010c0ab8b8103d6114c22c856d172a05d4298853516d107ae3c48b4f00222ae40ed8b9d0a9619cc58b86ba82af19e416a804380860046008815683c31ddc316933718a21702008c0110ef9055e5b08b4f008a048c0ed80110b7e2c5c2c7410196c22eb4034c1db008a048c5a78b9d0a2a3af2008c04502462d3c0ed8b9d00d22da45b08a2300221e143bf878910521e2c42790b7175a1e0c5ba8ba902020d842d388c522562cfc7d08ba282030c2c511406983b601a41ed8bac80d32d3c022812303c101160ed82a10cf20a0c0f5804500d220843738bad00020a945d14069808a0a0c0f58069175a1b9c34483732a4607b436b4069808a2d845a780691202031a022c1db173a0a0c0f58b75172a14fc3588b4f16c20c140c783350ce6240c47f8687098e1554080804510561e340ab4101854207ac141861d02020aa436f8bac8553076c1ec8b9c854b076c5ca82a1013e2e7214ecb4f03b60a745ce41eb969e076c5ce81eb1445010e5ba8a231572010c5a74283972a076c5ce82a105522eb45b482b51572155414182a50b7e2d3c35986730dbe09f430e945914ad0ad65a7888d14450a0e28682a505522eb4150843315622e8c5ca81db0b7e2e045b486b3169e19cc3f6883f06261f441418ab906ba13dc78983c30126191422f4283854a0aa45d682a108662ac40ed85bf16d21acc5a78673173a2154893828285530a945b4806903b616fc3598b4f16c2349ca358ab1041208b2152c2a1054a53dc5d642a596c20a845a781311746430c10482a3802a49d2150ca2316c2076c4f18b8b0e022d3a14ec36b14450a564878b60829319bc0a4414d8372053203bc25500ed043e01b810e851f23e448d4287a7720aa2140c54d09c909c620d83a684d319fc533422780fe31ba103c1c30e8107ce4f187a882fb187c0be41f1a1462bfa0a4c61f029107b60eb92cc82af1a1c0ab4043825a07b2020c0430081076e5118b9503b607945d6867f169e1a5c5c585250a3e2d820f2c52b2341076e19481d714462d3c55c8b950a8a07940ed8b6102462c5c2c789dd12ea421a0f6c1e506fe07b40f88ed3171507c655c81f116d21dac5ca41f1957207cc3d3854f03e215620f9cab90fc224ea0f8cab9070a0e0c1b0854f1276220c0bc87e906060a043a88fb5167d07b65ce81eb95720dac5b041e595722eb45a7812d03c32d8400a84f883b72d8455c8b4f02aa0c1448b812d0efe1e1c3c5874f0fce44bc49d83611716149c3d1811b0cd2) (ReplayFast.packedGroup 6 0x40c427881430dce19d4344811313ae10cc88d403f849a26c2009c1db03b2075c8d0839511f2003c00980af2876090c00e80ab050e18c2009d1a1002223e4373923b0732011c04d80a9002629240eb839500e24dcc91184f701961a94a05861d018200fa065d37309ee48940388a49247623e400780110842283c97a803f04260aa4463845b141102be8d0801111f248ec1cc8047013602a40098a49072a0e2c340943b0412088408a82970c3a13dc3d283e70f420f0c2fc8294813700c400f834f0486431c3404047a34202a40098a4903ae0e541cc88f900220fcca1d80470c3a02bc00f834f075e431c185887b013618d446385f90d0e08cc109829d262502be47c86e7015d02a60eb91a107321b9c91d88f9002246bc156890710a6090c340887b064a101c97a40138dce48ec47c8013008e02a4057c32507f612cc97a40a98022468400f834f218e0a02023c24501be0cea009c1d903ae46841cc923b11f2003c0088013244a521405589910d01004e373801323420e541c581d103ae0e6491d88f9001e004414380af09e213dc3d28047097e19a484983c310be4dcc2fc932306961b440fb83171852032c6628cdd15f2334421b80a88197334c34180cb19b616f40a440cb98f2036466c40af91f24684009828703ae0e6491d800f0022045434080cb06ee01c401f8c2302aa0a6c0574115a3420e541c5822f001e0d3c9118adf084e033e2bb894281970a1c00780110d024ec4038803f0426231c0578155196502be79782491e5500fe73d809b0c6a231c11982c88027075c8d08399247623e40078011015e08840238013019639ec501809b0c6a1a1c01f40cb975e0d040f78155060213ec79a4047a34248ec47c801109ee4dcc3388280802708840098e7b0252026c31a88c702aa08cc16481691f29004e5d78155008e000c1808f2f0a2609fc5db400f801e064c009800f11f20142009c15b001e004c0d281468027075c007c00f022e0dbc1388fa8801f468408b81c9001e29240ad801100260e2c1ca930f0c56088414080cb072a0e2c1178f690ce1032e45882451f52176c8954013a342003c5248c5f0a2e045c0ad80110dce19d4876868901960884067882102d6004c49789d70ce1032e1e08115028d011e5018211118d003e33a82d50dce003c91d8011008e055c0b088f9143612d42a981d9041a07bc06589cb24be007c1ea8e908197051c5f38e7b0bf2032a14aca9b0dee297a0f7c213159208f45d7938f107505860eb800e82af064c007404783260882007c6e702b6003c0ab8220801f1b9c4eb815b008e003c15e8327052a46849de838900220d9c8fc816103de3d1c8058feb1f2a0c7404d42958dce0c9c4eb815b008e003c15e801106ce0a540f7c1eb03de2a4ca4a850f0f0a29e451593bf14f50c9e315860f26050a560088337041e280c7ad825704923dfc7a8860f052a0c9a1b3cac9047a2ebc1b58b38866f0a6c7a341eb8a26145c69740cb918e026c4968a46808f003c8d086e70cea0d6c41083c1008e029c1cc8f5f27760eaa023c2bd078202f433a86e71042003c4f1867300220cdc1a083671482297c18391ab0efe1e1c3c887e7279a011c26081eb145e28a45188a330a1e1a1c065895c83d7297c0f58a9a808f29e45158a7d1122011a1b3c011057a0f04373800f0cea208405e83370682088409a8d2f0a2e2b5c7ca4341841e084c38b823c866f088433a83271e8e39ec79484ff1e920c94344875a864b128492f860d10b1003e15e91a1028e0f0433a86e7064a0cdc008812310420c9c9b2800f13c6334c1b3851706810d9e4f18c1d22690d063f68a5e866f0e641d5400f857a051c8d783c10cea1b9c41081230022003c0ad8326801f19d43738325001e051a193c20f04262ce45d888cd17dd0c960a39337216a3dc215ec0110dce19d42199147261a1e3c09184bf0cc21a940ad85f904420af44108cd3235e0c7c00781ef0ce61a1c18294430f0a1dfc408878b0df20c941938ea71ac6145c54f4327952e145c6ae4325860a1a1c11987150b120c940aa8a98863f083c1098c0c801f46840c7801107160e640d1819b201624bc7fc8efb1f9e273c0078ff0857b10cc3c7815b044219a4330930d02be1b9c8a382bd120e090c00891a10cea0e64871946d0d010c264f1836b0e0234ba153c2a722610c061108f391e8e055407a42e991620912166c5430b1d0b262fe876082af183c0ab86a4857b051c026822885030e6414042a99492084c5364099813231a214ac24727ae2124764409b940e026c575813515a50a06174892e84bb32e45508d6f1a722b1c1098135131216c2100c21314fe325c67e8685060a08cc100422fa95605aa100c6252626202c40a878b0ec61e24192825d02c6510a0f7ca530a2e32b20f0d3bb266d06ee1e5939d050105f642493bd073904c60978a48823b31944da8cb28183084c54d40a99e6e396c73f40259ff600942d7810b0152047428c822e815316bc08586e1004a1abc054850d002a1a3c14a820902221e7495c81bb044d009601285af0152143400a904504020304358829507ca4bdc10484ef0cca133c370810b18d604440f092b90375009609890450b5e042c10086b10152005428c867f004a29c2098c61f023b1abc054810d802a1682060c519153102a6098810d023a030460d810d0a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4f18003010a022446788d311921ac495b87f70ff64474025885a80d7000c03580ad010202cc4678541119102ce2a2854f135902b649c85451171020604089ff0d1201ac29387db0aa61b7c33a8003015a02cc3cf90f4816723042a28980815b27fc001808501124f3408a879702461fec3d184bf0a7a02cc467406b93fe1b7c344867500060204042808913ea01ac29392d90fb6154c05687fd0a72233c49c8981022a02ce096889c815b27d44ff86df0cea4b64001808501061d443cc80ad279a065445c40ad810a020c0ca88c080d70214044806b0e9a1d2488e9127015a000c4678939135a04dc487896080d7000c03588dc815b131c29d406b823626fa032c4c70511012e45e949504121f8c260850f11f6405c2c185a30786088c46a4003800627fa005c5250455000e08980030015003609a8d2e80170034005809c801b0204006843d00965144a4c925700e9012e025800d001601940e080f320d60a4a032c6df0d121c82025c00d06de514496b81c306f9003600586df0d1202140448087001a1c847ec400d8016067436f86890112020c04387211e09002e0448083010e002c025800d00ca3c1448c945125ae3ef4016827280cb10f4006804b001601940e0806b015a46f44c240ad810e020c0e0818d1dca3c1c21f85071d0d01ae06d80d680cb003402591fb29310036025800b010a020c043800d038a072c48c8eef23f644aa006c04b0016535c34486751232452c99393ab005a19ac2b080830112021c78280df094a12843af800d13dd012e1ed8c2d0016020c04480871e0a24641a3817f24a9003695182411e01002e0ce835d0dbe029c33a80850112021c6168fd905321b22001c0850112021c001835d2876002c14c804b033a3f62005c6750dca42d40058ed70dca343c65b940480170d74372800b0a4e0472005c04b0112020c1ae943b05223c3437282751e3e0034790858124ba073c6708f25001613ec78d400b8166002c0448083092a101c11a8f230eae3c02006c0830112012c1ae943b052e3be41488f0d001a3c6c00880890106095412b8e4b081e3c8a006c9190106022478f800d1e024fb40c080890106478c2808ee8801b092448c81c5001a002c044808303aa01948908f2480970d7433a86e5216a343c65b88630239000e08986e50a56045c06789f50252160447281d5000601ac85d8919093a26ac22d89372895000e29581d50dca23942c086c711f204c427b8003015a06a400f804b0ef5000e041814d000604ec21f845b298e109a09dc08901063c7c78e8f1909b611544cc41318d8e14ac0448083176a4d9c4d580031e3e136c098889502ca4c747744131886618c2094c0cf022e1b9425d84b3039e15dc09881291daa15bc3d24129819e27d408b89a30a9a1b1c094413180d642ec2218918819f23e429581310102033a098d43b06ae27bc3728675010a020c043858111ca0754898819f1dde246403290a71dee3bb42e789cb1de5045e4a484490dca19d40a186c70c56083408b8131027622ba08bc6c7022e244a0a1c9490dca19d4041943b1f0244c41af88af0ed2000c09a89be827704d408a890d12f24b7c0418087026a0efc08a8986826309ac4f44129a87625244fa86e51226045c4cc85431359044e08989ff023f14ac007411d8cea50ec85a89f5137e15344d14117a5be26ec08b89b68237153c0428083184204c40cb4119a56e1fcc61041178106021c97d876f11e1044e4ef89ff010a044c29f89f51292045c8e387fd0f324f34a49888a822f045c00780890a5204ec4ad4117822e2924044813b1255045e0448085256e1fdc3f183c5115d04563ca93cc8227227449c800f022614a44d641138a8e4f0c3f48789287a2582065c089210503067ac8fa502c63a8205bd14d000d02be08f8c5e815308cc65640a58f42190c1a6409b8c5e0292019d1e10565009e01480271fa600ca037c9c5220208c4a8b404f9b721b22026c1bf046d011e4269296801f1b9c4eb800e802707d42ef400f9f52183c023804d189a31940268c69009a2924009804703d6003c7d485f90b0a01bc61f404d8022003c00980471f5217e44f1809b009e161405480af09824f0c02687df0d6a212c55a40af808e00440078fa90bf2026c100804e8153283c0268a7e809f2a6c0238d35234200440078013008e3ea42fc804f0d36278c08e8fcb0aa6548c66d409b8022003c0238fa90bf20972027cc5f1a5e11cc260804f1aba34345478213026a06ea027c47313c61a0c0268a8d194e4f0c182815504662afa026c9e328f2204c40a87e70f124f0c0ac8a52808f004c02391a10716073492a40478dce0134023804f0866214c04b84f1083613a2023c04d04124684023801300221b9c1bf809b00ba02bc34d85b710a64eec110822523be09d41ac81f703ea275c2008413261e0a7c05b818b01520c341c586d11f0e0c5c66b851705de054a05bc1f903ee239c88140af809a026c37384e909e2241c42988330b72515a04dc04d0866026a054c00f141e2924009952314be046418391290b0a2a8204dc85309ed013604d84f7013601348d08907055a057c00980110dce0e6445890e322fe275c1fd8680813746841cc86e70136275c00982e88137046c9b9801110f61004340404d809a025a023c013008e02dc8d086e70cc2275c1c58f92808f) (ReplayFast.packedGroup 6 0xb601280150cbe00044f1802d0272048c104941115b6231461d4081908a1f84012865f0002187408992b90412231486185c107860452016c66100021b8c4f1860709ea0fa42dc8fa705e100060168025002a0004347869910861fac6af8905153627946a7406587320202028c6d9094a1b5a016c1d7002a00b40008051004a04ac2fd80150cfe04a2028c02500a24d9404486b1000219fc1f78ce880a31b8c01280150d1e0d6434c88450f020144305910700ca01fc080829b2a05019600a80f080a3009400a802d0412000408c402d86a60dcc08e802d159a0f4427e81c5016500b608e837306a613f410c813100ca061c21d802d04de01444754131823a06e427e412b821603c208ec12b0d1a0474a378d3082570d4c09880250dc60d4c883801501121a3c095867b00021a4c42287e11a6a25fc45d41318256198c87e860b28de06c2095c6e310ca1652078cb2500fe03c469a41198d3221143c0811900fd04a67d989d8824f0ecc23c411d8de62b341b983d117be0764582411b8622111a08cd1ab28d631da08bc025022e1a3c08c953b044e251c012867f0d2621143c0811d02362bec3118ac0823b31ac3118abc82370c1c08d95010c462ada08dc0250c122b145888aca823300944f1952e822f1acc3578691247a118208ac68f2a76089c08a84e70c462caa08ac68f2a762c0c11341138d1e089ca358b00820b1a3c7d7410393c634bc7e58cd6819f033c5a340f382ea0faa06dc68702aa1e2c3f5912f1896142206bc305121e24f43bf85530f161bac9d940cf96e2305a065d1ab15f902ce0c394c500c9000e00182f28153149c00740898112356c05480ad8a56003c25840a98dbe1a2462c8d470152353c2198a891a52278c28e8fcb19da33541b98f4c8153351c36f8c591aae28b40568529228e3ea46a980a90bf22e5466a828f06c6341c1ed8646815b355c30f8a2d1a8e34a462c871b151102a662c83070b0a16743398b95116e39dc3bf82390d061be425f89bc814b3f2c5534089817602941a980011a9e022462c86e3118a1f2c3f28b1b1a8e0ee469440a598b202a40008ca31a9e231400a8b1b015a351c0528084815b0ee493a84f9024e34a2054c0011a9e08b4052ccd518b208248d58789109e19fc1039132811308b41048c590546328a042c6e10cee021411686670cbe164c42894c921a1017e09e83df00be31fa043c13510fd020e041827b04fe37fa041cdcf04f23742002c10500090026339868d0d1235e433d86570cc619840088cc104660c14041832b00fa21244e793bd277200244b582431db6085406d80df0db600b40188ecd19be35ec0c2815d07f60c847ed903d0b123eac828878d0a0a0ce2041c68919821a346bc8011046619ec041836104c60b02041c3590d120cbc040c6e30d1a05f4344923b0102086c308905512090206371839d01021a340eb817d000e03f434486630cc24b7c0418aa71af21fe45618087184a2bcc4ba812d05fa45041658ec918f9021e553807d16a20c14441857f1719020e371808125be0e7434681d103ae03f40be80c70ab6488c032897501fa1a3417e920b22a20b4422183fb0db60094866857519410206371868d02fa021c0408cad1aca01f40224081810e1a34371817d01021a3434480070106000491d913d0436184482a83d91939021e3718081073a154c36d82d1212d020e3fc855503590206371868d02fa001c34480870ff206b40528b6316a202045c69419144902063448087014a2d445b186e3073a1a340be80811682020c00387f90152525c5d284c70fca02245748abb1c9a05d40b984fd16d502a63448b5116c6131c358877f109616245d540a58d1a1a24371817d000e021c0d68081010608cc6128bd1041e02a40528221200a432c36784df0b1902a66128c99290621b418d40a58d12021c371839d0d1a05f40408bd1000e1fe426387e51916022457980951c9a05cc0ba84fd18f902260e6920b02dd021e371868d02fa020433d8083000e00040088233010e4e941ec85cd193a32343f2864e810f1b8c346817d0102020c00880a9000d020e344868d1af2021c044808317360f645c8408998be0f6462a408799520f6464f40838d1a1a246bc8d6507b214548778bf88103020c00086e3010e44f434680811a95021e04180010dc61a341ec913d01023572042caf50459020e37186890d1a35e489e80818d121a3410d8611010241d426f90ca81031a24346821b0c2241d4367810280d75424a044069a956060a032c189030e006c052404b82564c32021cc4115ca02545e040038006185c00180430cfe0a92021c9930086000c00089e8808721143c0874b000625244b88043124241fc0344043800602140419495121e0824091822d0462430c46e8c21137d000e08989930086000c49040438096044c021404b8096083c4a4404b85ca020c04382850ee61eac8e1400393fe000c04486df00d6012c03288cf11a622e429f908313ea1ff43cc93cd1f1a2302032c06b0106019404089c712c2117444e40818226264c03589ff13be15140428089257e1d243a791270f5a222429c4065810a022404180651271012e00180850112020c0258939117224d426182888097012c0358081135a34bc06587f3257d02060428083184202043a68961223a206a040c0850112020c08c404b8ce6)) (q (ReplayFast.packedGroup 6 0x388c3088407083a171470c8e1f017e001c2fb824f1046121c70d8f75096a0afa05fc0171c0a03ac36286bd0d86259c0358e25009e123c0b4900e8117005c702825b002100f610c88e8803300f401d8dd6802f005c00c808f0052022c9c0936c80d70164630402d8cea040200bc6c50d7a19e43618017028e00b41cc829b009d00b607e91e8802f00b40358017031e03f433a91bf0666247c0f1921b1c4a03146d48a4d13d602fc70f840b083a386470e80ed058e46e400340bf8cee19d433c80bf154e292400882131fd1031633a83330bf219dc33c80c51c3e02fc5538a490022043c3508fe9041e53aa062c5630816107420b85750ca238740628e16817f1b1435e86c302ce05a46e1815f009d01ae33a8679073201aa00bc6c50cea19e436190a90836108c2078421235e48940d4847b253e325400b80bf0732178470f40bf8cea0ccc19689f71a5a387a00bc6770d8a19d43618aa7047a031c00b82b080d7075c2f08c44805b00b404080151c4500b603591bf0732073401640818cea0cba035c67501fa19dc04088e900d6038417f8675154e19dc32c86570d8a1af433c86c30732388c10d93171a7e0fe409a85f3009e3dec1a140818cea2a9c07e86770d8a1af433c86c300d60bfc1cc8e231baa4c5c69f93bb010102d633a832f1ba902ce2f9821a8157085ca5e40a583e2031a016c6770d8a1af433a86790d86051c0164081a66e04d4027406b8cae1af416789fa80d319dc33a88f2808b19d410d402f8cea089c1098044805b25fc02740098d1200043468d79001200bc01695091a8601a4370867b0cae01ac1138081216a18bc96c84d7248639d409b80a505ee32f463e861f26e9029665a81071aa10206344868d0002350c00482271af200bca84808080d71a2411380010d1244044aa868d1af2002401795091a8601a46b3867b1af635d46608d5b1a46258c182843729da01ac0a4883905ea172426a40819aea33043668c1480131a243468d792a1235ec2c48689005a089c3468d791a863304425877f0012305483f8bac80131a2411386e10f3a0022034c68900cf000469f406586ae490a016c02d0003000405d402f8b0a16246b9402d8d12089c3448d3f005e1a243468d79005a278c6b3867b0cc6004466083050982019419a8d7b0d5e16244178839106e1954413878d0fce1e2489684e320fe0d849fe8c1521aa0d24118825f1ab6039c69140658d12029466f402f805e1a246ba402f805e1a245d686890d1a35e403285fd098224b469e406581b21ad4150402f8d123302016c6890955006e1b98bdf06a61b8c01681d703b2006ca9186d710ca013200dc02d03ae000c0008ac322020dcc0ec8aa728de0d4c37186610cc643f421d8187003600bc055844500ca165c05a806700d225d457683f114123104645870119fd019e0009509158628ec289897c80cb10ec604402d80060dcc1a986e3005a548c032946f06e61b8c1a98003077900b6001837306a61b8c01681ed0dae019603289d2805b0dcca3783530dc60ef2001c00f0d121ce400195230aea34c2001c00f000615d439c802d00ce0b82016c00f000615d439c802d00cf0e2c92a402d8166003c33880030aea14a44f184b90aa6143445085f9276200b40338b6704fa040c62f40678166003c33880030aea14a445085f9005a001c20584170846107434480d31ca63ccc33a86e318ae08841a793bb06b20ad499b839d01820dd4369824f22ee0e040338080805b0044529807d153e2a3c53d80cd152d000e059800f0cea1b8ca2892d726920e2c45085f9083a000c1228423017e00b429481e50bae00448718a53087a315c03e8221054e0cf454f8a8f14f603363e98a6e805b00b4a2840bfa8a20e2c4508417001d000ea4c800f28a20e2c4509349070e4b5c05987390d121b8c1bf824501a6108c0668d050946183c29481e5082e3ccc0ee8007114210742fc86750d9218c413a80bf01823a5c001824f1d52141c73440bfa5ae1a2433a90650346512c867887d0405000e11d80c11d2e03bc15c82eb00061de44b28e690e0e02fa066d49925ae02cc066863e816703c4059945081e31a2437180f101661b5a078c00f0aea1ce431d856081670e2c3e34085827a14b2033c18f18ae001c11093bb04ea0a9c99b8f11010a0ae41278eab1d6a3aa4033817a810b3a8478580c10d4102060a38e5700ce18d2031c221050500b61c582e08003000489e802c80ab127c08d402d800202cc0168af50002164405988c5005a01540408015010a045a02ac62b0272181c1f48062805b000405988c51ee200b48f6821c805b454400080b30c5600b433b81fb043e0fb402a8c7e816702cc0eb802500024ae40408cd3002a08b4104952f064651ac39340b38102334c05982f125720432059c001045a02047b890f3041203c428d80b281e300041168081002a3dc4879835b005a19dc347832f0dda3ef407888cb0b6a178c56c877109d6009408240f1800208b40408f71005a19dc0fd83c9067d02ce95c8cd3002a02cc34c884500fe1e043368315060a255a059c9e3222e1fb450e4081805a473c3a1402d805a0004040822d03ae19ec08880890d624ae400a820a81030004016865f118a0f8431585c10ae208fa016c025002a19ec34988450fc2197c000802d145a33a4089951901020824091813914c9) (q (ReplayFast.packedGroup 6 0x23c0218037012221e40838e10806f022c01b80050bf20ff4024948101ee19dc33c805712e6010c0478023008a049433a8039007602ac05a898b245612cc25540b5892e03aa01cc3fd0cf23764055803918a236ca01bc0570086023c045800507fa039404880b51bb2368401b80aa816b1b0c00b86c5056619dc33c89730cea00ec06887050e2202ac6d5827f2462063c4e0860b07ae36ea055c6770cea039c45f40918116001400b86770cea38246e882590076039c95740578cea19e425a84aa8087023c045801700861124231846d1bb6382c0818dac8087023c045800507fa008c0228049024a17e400b86770cf2010c07b94811366015c7188ddb1c160fc401d80d1073e1c0c3de931f1c7e126407540438cee19e44b9808f011600141fe8023008a005c36286750d860acc04889c10c1602d46e88da51b6e28ec02180ab07ad02d6045860b0d86005c36282b30cee19d405a88e91b4102d6002825b0116182c33a8ae8814b19d413f8c148123039400b818f0122376c7058dad04ae4a3c8e5923081231b1404880be811f022c00283fd00460114362808f1b1e26cc23180bf014a02462ea89f2808b17e432c865705b617b4022408f811e001402483fd012204942fc80b501ee5204075c881097902d604783fd1b1a022c6c180171b0e001433b86751afa02940c792310e2646640738c3c814b360c00b8d871afa09fc36186c5056619dc33c89730cea270430583d71afd023e1fe8d8d07520124048808b1b06005c6c38023000a11242368d7d21021c4c8cc931f187a36642e282db0c7d01de6c185a91b15012603b8049000a049432b86bd0eea1b6203bc405000a17e433b86590cae19d403b4049880a00142fc86770cb2195c33a804900ef17b410d4049880a008c002812505b621e201ec0450009008e00285f90cee196432b867501650016002808f0cea19e401185730a59008e202841d1c6e1b1435e86750cf21b0c72285071b92071c8b684d1003e0b7400088d1100a14b200fc6570d7a1b52002c6570d7a001424c84970da9001604586770cea00147208ddd080e04443084005807a023c0458017000a007c03b84130032029402480b50e06008c6e8918b1b99008e00b80d11bca092c01140b5802e1ef48bc80f1016a095407580d129ca1c2c0ff8de281e3005c6e88dcd1b9e093c81740b59c12379470383a10496043a052c08b011e00f4002801f00ee02940fe9180814b0b6420980170d8a1b0c15580b50cee19d436181bd110a23a4052802081a309542654077802e384c6ef842b1c6e0954075803b00f21c0c3de8c3d217238f200fc005007a023c0458017080e0ff47098ddf0032095407580790e061c148bc871129ca37ec0248e0300ee17a400f8e470c2a38f2024c0ff1159007e00b84071c262e1448e8449210236c2002c03d011e022c00b86c50d7a1b0c2e28005080e0ff4a678e131bbe006412a80eb00f21c143da89cb07f638f400f839f0092134426e83cd089211446d880f7260a06f444382aa809319e4a254005809210ac0458ddf0b8a023c00b86570d8a252c25a899f1ab2001407886d30fb501262e28048807b19d433b8d9729de00f2048cd8d1b26125c082403d9b2e101c6c6808b1b06364c00b8d87011e19dc32c86570cea00f46c293e705ba024412492a4812330f427d894b1b1e365425d81cb1b8900f60458d83002e19dc36286750d86024425a8d89139e0aac01e832a8123022c6c1894b1b25023e0478091083a365a048c08f01a2171400b86590cae04342028411083a17cc71b94c11c5a384c16d83a104aa03ac94787030f7a0fdc61e848d1c7a39140488878821b023c045841d1bbd023e04580b5021a0344088808f1b1a0454082c4fb1b29023e08680d10b8a005c01d81131c1238dc713825501d60aec03c870322f253946f885db1c7204cc0828e011c6a023c1698878822703440868113022104562bb894a8227005c089894b0aee13ec708407b8076171400b80230e061ef48bc83f7021e123c6f285db1c29008e00b807900f603940b480231b6d044e12a80108223171400b8e411b26383c7198413007609540758e2b00f20e8438187bd22f20fdc2478e430bb637dc087c1e91fdd043604584071b2e377c72094cf1296377c01d80171c2603ac12a80790e121fc436286bd0d86158c25a810d09a213740b4860b0a4504362bb815f1c8a13fc6e44107802e03ac27d8e0881a31af432b80d10db104160db84910869040e12a81212101039600b80eb01ca3692068c6570d7a040c0688f928207125c2a9808b002e19e40818019009238b46cb8e131bbe38a40758255057603fc2bb84bd13c6112403c87030e0a1c1c3de87b10e221ed48408db1113638f41d183cd020a14342028e370e3e30f430181b3035e1a0c7c141058d8a1af43618e4109ba008c26840498cee19d430840198032362c0248d828207104c04580171b2e384c6ef80eb04aa00ec43c857720ae01e4224846d0e0a36c4388908081e3260c58740ef802e094c1288d86808b19dc02240e78b8a086a06cc6750cf22492069c0170cee1b1436180cd83ea273c062d0350441022e33a832f011502fe33b86790762118c1f8408b8116385c02e80170cee1b1433c86c304420d3c95483f108da00ca045c0170cee196432b86750cf20d3c7028d890116) (ReplayFast.packedGroup 6 0x6660d83df003213d4332801d25e213dc05c804b01920cbc21194290462082413483dd0a1a005c04488c505f6030456e807f013e06aa00ec00126020f7c00c84f5099e13dc00b8085003a0d74741401d9ebe029c7414019803a00c41ef80190c56068c63f4019803a00c41ef93011d0a0004741801909de068c0028661006200a400b83df18fe1afc00f810921b2015436a401f8d7e198425b84af219a3d3403a86d4803b0f7c0d1801d21463244162841d0a064c0400089c5003100760a080170c3a18ac3179301003a0064162401d8056081401340198002021200bc017003200741ef81510aae007a00ec0170032007400b83df003205448518021058a050409f8c91083a140c04e93010046028c0e680bb138a017a011c6f5044a0352010c3df02a200c400fcc7f003b029c04e40199836005e0858001003a0f7c17c8aa700320b8c315821d18fe014c039894d002d007608582f90cde16741ef89c5010a13bc98680970cd2133c483809b00a60a3434f401998ce32d46b0836b164d005e87e81de80272cdc41d400b9ffa002a002c679000a19d449240058026006400b80050cee196432b86c50cea1b0c00e840f044e184400885f7229a37744e7820f04260aac606401d803219d472086770436004c00b8e0f1c82001432c86570bde45346ee82570021006600c8575170d006600f80138102004a00acd2f27ea317a009c0050026005400c840d1c46005c70280050cee196432b8675043600442f98257229a375200cc0151c46005c70280050cea19e470f8f751296094405b8dd4802b001433a8679084612ac70f4013802638740028675002a388c20784230836386470f8e1700022a9c9cc92251b51005600b8e05002638742b180050cee19d400c840d0832386470b8351000e45346ea85a9002a35d200cc0171c0a004c09280050d7a19d42c080f9009a0b6c00382510201004e00286770cb2195c33a84210812388c05980050842388c20a8e17083e387c00b8e05229a375412b8042800b19d408080230032004c0028021005e00740408d88803b1b0c00b86c50cee088481a81e7003a0abc1a793bb0b8a19d433c806126d6096c1278df51bf6001c6f1802503c20ccc6da816902c637dc6e0841708160e2c8f18def1be237b46fc848105ce06dc8294025856e37ec13a85c50cee19d433c802d1bde52d4381870d0eca1ef43ee826505ce37c42ec840b1bfa37dc9ec89c9004a34fc3e98d74805b19dc33c840113662b7c6f88df3014e48040a587c5005a36d2017c01701023812016c70d1a41008e0098005002e19dc33a8023044207dc8ec8275255200d402e8059005a00bc7068d871bca36947038db701de4a5c22b8e13103a280470481690816383a017c02d004607dc954805900ba00d433b822104ea476400c8013000a19d4017825b049e37d46d18def1b6a37ec94b84570e32207450087dd1be205a49ec85d90816390a017c0050046476401681f72552017401a8677044209d400c80130cea36446c28d7d1b1603bc94b84571b2e1c6440e87dd1b1a4f642ec8d988047004c33a8101004300840118d83049e3732011c25512dd008600b8d871ba2092c6f240198026005c33b86750c22086c6cb8e131bf6093c0804013802e19dc36286750d86004c308821b048e365c70980190042377c1558255167d008600b86770d8a1b0c0fa80c4803319dc13a8221002e384c6ef82771c05004e33b8675005e004c11080191b06089c18f80108033008c01780130042006401b85db000201a201bc6770442196432b85ed082e004412a80d91bb9006633b802f0026088401080050852176c01d80190b8a00dc71c8e2f1bc20b9c90c80d0806f004412a8dd90072375a017c021004617746cb801104aa034c6ef40138042008c2e280050cee19d40098d970bb6366401e8037082e360c6c9802f004a35d201ecd911b1a362c01cc2e70f861ffc31c40138042004c008825501a63762009c005007200ec2408017000a4dac01085c50cee1b1435e86750d86089c00882550102375470b801300d6403c6d4804f025a010201dc675065e387201cc0170d8a1b0c01b83648043008c00280170d8a1b0c7098e0d0bba382401c8365002e00142e280231b0e384c2ee8e090bb63854706803d1b4a00e46e886770cea008447480c7089200ec0228e071366382c90091110f7e37fc8ce805a808b03b417391990fb21cd201dc0171b0e00ec0028e0d1c1203b42e28045082e381c1d082e70f7e1f143da870d079e084403c4045800a005c6c38e090cee109c70789b31c160ea43b3807a807b005c7098e0d0072374433b86c50cea1b0c04982b3004223a4063844908f6105c707803d139e020a01ec519140100e600b86770cea00dc63080130442381c01a8da504ea011a011c0170cee1b1436180cd002e008c6c386751ba20964080403780ba3182011c037002e19dc36286c30022095c0668d82800b005c04580050092008c01c8d871b26360c03b8257007900e602480050046022c00b80391c1e37447038259008716a401ec6770cea19e44ca4039800a00de12d802c804701240458023007200dc71d4039802e383c6ee86c50d8626cc23182b31b5e182c05240378092008c6c980171c1e022c6ee803b07fa38cc00288bf0b8a00f2011c00507fa008c0228125002e)))) (q (q (ReplayFast.packedGroup 6 0x8841898f8e804b000437380248067006c6268ae30066292201ac0010ce202640034033806a308a006c00d18bd00be03882df006209647a04029875a00fc04040238002003c351839911624f14447402180020e54987401d8536006e0008529001d005e000847b08ea1b1c21e8e70801704d4043826c800b00042fc88a08003000400b800480030004113400989c63f24057400180ce00044f180770e0200e2000c08901360014370892500ee002c030800927861fa439d87510f1205b40aa804103320c6c049801b0042000200dc4b51891002604484c70012035c024400b800a12d43708025001601a40bc8066801718ac0118c48800b001403b8517007a089c33981450111001602980890a86089c33980050d6600f486d800b006e089c0028ceb0021002e02386e100360074025879d0002161c02c8089098e001411383070ce601dc0058038803b02240298543000a089c01e805f26e9006e0238089044e001404781d722820132005c6b300dd0016002804300a6006c014803d003a002c1ab804b0112004411385430d5e19cc314820f10b6447418a90a10ff6194c18194d4803b00a417d8037044e00440268673041e0a2c00e80b11ba500a600d8064800b010c025802f000a089c04186af007a00a2017c00500bd00a62c78038804f1ebc1c2401d812a0bec0328da70515002e01b800580160dcc1bc801d0c5e029c01286cb004e0d1c1a28985000a1bc49418028804f007400b802706ae007405381a90246002c317807b06f60de401d80010096187c357806b01c203fca258029888e11da013c01d06ae002c1b9807b1fa9007600e800b004e0de401d80010096187c357822706ae157404488811e2e016c02e81230599009e013801d00160dcc1ab80290a4a13bc330866920021f6a014c331005201d404640298dc24f1a013c22700760074370802f0112002c1bd837906e60004025861f06ae229c00487db0daa1434319809100ee0cc40ea8881010a3eec2518073004e064441387e300520f0c956806680530d5c78880a1112e0a64176402780aa015c2a081a0803b00ec000804b0b0e187c113866f0112013c35784c7003a10dc41e806d11f61554022401d80aa1a1c976400b80161b8c014801a80170d5c005801d0522009c12f82670066012c113803b00020144044403386ae009ca86803b0002012c00b800913c600cc18c86dc806703f4061401d803a0eac053803306ae0d2c0d4830f002e4cda00ec00b04ce5434025822700760074044825f000201e436d86e100a101e6000825f00a215744404051809e161c30f86af0cde20f4979843700a10076005825f0076000402585870c3e1abc11386330c32209c00e817301120144263838c80a3263402a401d80a200ec000804b0c3e161c005825f0c661864413911d044e0d5c1a58303003a0a64a24405180760004025861f0b0e002c12f86330cde1b84044804f1151002ea86803b0002012c2c3861f06ae0d341a4941d02e605fc04486690cc6025c4c2800b0d7e01e2005c6d90dae01442a9863317fe03ec02b800b0ac1025e1ab83490cc60d340448173007600040258587013a1afc31786d90dae154c3198096813b0d5c01383490cc60d340bf91bd01be0b442b086dc81371504033409797fe014a048c49f088500ee044804b012e08c41ab862d004e013c113803b06ae009c04840978462014a048c4370d5e3bf4048408f83ae0a6c0eb80a900bd01d6047807507fa17e43459191002e415c04b8499282e17c42cc917e812f01d404780170bf21a2c8c885ba80eb023c31e84a7002e011c03a80890aaa131c01c82d700ed02468418046811f023c1f2821a811f17e42088fa8811b005c0488089099a51d4046841d0826108427b8077011e066c0af90cd012e20040b3906f0a663f7204bcf850a663eda047d0671d56059c7d8408d802e02340478091099e01dc0ae8f6d1f7205940b19071083e3aca047c091099a022400b819b1fbe023c2598577088241d429990688123005c0bb80770586066c0af8fb9011e149449b9071082a059c759408f811e125c2dd408f9fbe022483a853320d2124c2dd408d81ba073c2dd404f8a7e150c0274033811a00ca045c0ad07b502162bd867c8107021400b8082810b014c2a8804c8107019c2a7804c8103393c1298f3e80ff085c8d587850efe20a43c88307034d01be3438a42804301bc113862f004246b4021407b8c5e009a03cc355036900060008d7480ef00045534075800253ea039c0011af101be00089f880d700040f9406980023a0a032c00115b90186000859680bf0004131405d800226a202dc00112ed01660008cf480af000467f40558002322a029c0011a45013e0008d12809b0004596404b800235ea024c0011931011e0008d6c808b000465740438002337a020c00115e500f600091008077000403740398002330201bc001182900ce0bf8181014e0d7431789850066038a01ac12f1276144ca4d4031911e096c12b91551c9d00160028126805f0014032402d800a0b52015c005104100a6002881e804f00149214025800a42d2011c0052261008600292d8803f00143e6401d800a1b2200bc0170a52003ca3340198f26163c07a4017800200745538019002e022466f8b2d01e635b200ec01d0d7e18bc106401d8eda1da402985250452) (q (ReplayFast.packedGroup 4 0x1a8c019850d262223343f48a5f0e761e24011817105be096406540298002005c00d8003028e004400786a322aa00bc16f80311ca9007e000811f0006003c00b869d1162007a012c399002d006600c80218002047c00d8d2f000600cc5898a7f06d6325a00cc001002e000c00d81470022003c351829b00520824000801b00060a6c01b811f13c600cc01087928027000408f80030066006c5908a93061232b2001c001023e00041ad803300361b9c4f1800325be00ac01293650032004c3f68cce803300040018025001e005c373802b06b64b7c34e803300322a6c52f8aa300fe28d200cc00100061b9c0158cd3004a0d6c96f93650066006c4f181350031000e0018000802700cc00d8012806f000435b864d0c9600cc9c3800e804318740108016805b0004019800f0a1a0c1406d4017800200b400d88a1002e003c3e382e10846051c14d86710022088472b800704963d0a016c001005a000a00bc00106b6000c04585a70dce4b7c45085f9002e00dc9b2800f0a1a227c0444037803634d4019801b199e2fcc47e8d3a802f000400d835b0006229c34481d3006e0f0c00b92251ca61b9c96f85a70f8e19c403140378002003c20e88a08067000400180010066009463586e7023e0f040158a4918ca30a45df8261017a308c0aa86890e42) (ReplayFast.packedGroup 3 0x508c6534025804a00a2000c0db0001000e00180ce80670b840004031800641aa017c0030d8100b60018640805719c40004029a3420002012c52b0001008e36f800080431a2c000401f8d12000200ec5290001006e0018ce68033000c53140178c1a000200ac0031901004e3538000801f000c194400983be000e000800f001201c400180330a1a006c01080130536130498887df0fd21cec3c48015103605c452940158006284c0168af080130064012802100020074001811f003e12fc00d89e3001e143400b801500110076001801f0cd2273c764801d0051005e00d80030536000400b8003023e006c0a38011001e))) (q (ReplayFast.packedGroup 2 0xa400e89e30016006c00a8003005214340008019005601f2000c30509824f0c00087de8007000c015800680170094014801d13c6002c0138035004a00a400e89e30a1a007c01180330a3a15ac0748d34804f00ac03e8aa08017294c014801d192e143401a938b0ab2002c3f48255004d00260128008806f) (q (ReplayFast.packedGroup 1 0x48948d7802c80073acc46f904904aa4f148034001804a00040088003004e2942001c029003a003462f8d2f13c614340a78213006600da000c011004a) (ReplayFast.packedGroup 0 0xf0022009400480010042005c0098007005e00140188002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33940 : (runProg 6 (evenMask 217) (s33940,get4 s33940 0) p33940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120 h127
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z7526 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z4724 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1847 100),Z5292,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2681,Z6466,Z2681,Z2681⟩⟩,⟨⟨Z194,(R (R Z3986 u76 76) u90 90),Z7852,Z194⟩,⟨Z1089,(R Z4866 u76 76),Z1089,Z1089⟩,⟨(R u7 Z1984 7),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z6775,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5004 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u43 Z2198 43),(R Z5725 u109 109),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩,⟨⟨Z631,(R Z4391 u109 109),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),Z5963,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3564,Z7174,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1863 100),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 Z2780 62),(R Z6555 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z290,(R Z4022 u76 76),Z290,Z290⟩,⟨Z1116,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3115,(R Z6829 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z436,(R (R Z4243 u56 56) u120 120),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R Z5039 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z5748 u117 117),Z2261,Z2261⟩,⟨Z3386,Z7024,Z3386,Z3386⟩⟩,⟨⟨Z683,(R Z4540 u117 117),Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R Z5179 u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,Z6046,Z2564,Z2564⟩,⟨Z3611,Z7225,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7650 u28 28),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z4792 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5371 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2938 57),Z6694,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4067,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z4923,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3203 126),Z6876,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z484,(R Z4290 u90 90),Z484,Z484⟩,⟨Z1475,(R Z5071 u84 84),Z1475,Z1475⟩,⟨(R u62 Z2354 62),(R Z5817 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z7084,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4580 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z5206 u90 90),Z1706,Z1706⟩,⟨Z2611,Z6182,Z2611,Z2611⟩,⟨Z3645,Z7270,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R Z7752 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z4827 u76 76),Z1032,Z1032⟩,⟨Z1950,(R Z5401 u90 90),Z1950,Z1950⟩,⟨(R u121 Z2956 121),Z6750,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4116,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1183,(R (R Z4948 u90 90) u117 117),Z1183,Z1183⟩,⟨Z2157,(R Z5600 u109 109),Z2157,Z2157⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6899,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4339 u91 91) u109 109),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1553,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1553,Z1553⟩,⟨(R (R Z2449 u107 107) u109 109),Z5841,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3509,(R Z7129 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4664 u56 56) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1750 100),(R Z5260 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2652,Z6398,Z2652,Z2652⟩,⟨Z3708,Z7367,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7530 u28 28),(R u1 Z12 1)⟩,⟨Z864,(R Z4741 u76 76),Z864,Z864⟩,⟨(R u100 Z1851 100),Z5296,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2694,Z6506,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3994 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6799,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4190 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1245 57),Z5010,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2212 43),(R Z5730 u109 109),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3355,Z6980,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u109 109),(R Z4408 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1637,(R (R Z5153 u84 84) u117 117),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z5990 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7185,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4769 u76 76) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1867 100),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2792 62),Z6594,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z294,(R (R Z4034 u76 76) u117 117),Z294,Z294⟩,⟨Z1123,(R Z4904 u84 84),Z1123,Z1123⟩,⟨(R Z2052 u36 36),(R Z5489 u91 91),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3120,(R Z6841 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z446,(R (R Z4254 u90 90) u91 91),Z446,Z446⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5048 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u100 Z2282 100),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3415,Z7039,Z3415,Z3415⟩⟩,⟨⟨(R Z703 u110 110),Z4548,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,(R Z6062 u28 28),Z2576,Z2576⟩,⟨Z3616,Z7246,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7695 u28 28),(R u1 Z45 1)⟩,⟨Z971,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z971,Z971⟩,⟨Z1924,(R Z5377 u90 90),Z1924,Z1924⟩,⟨(R u57 Z2942 57),Z6713,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4083,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z4931,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5543 u109 109),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6887,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),(R (R Z5077 u84 84) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2362 62),(R Z5821 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,Z7092,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),(R Z4624 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R Z5216 u91 91),Z1720,Z1720⟩,⟨Z2620,Z6226,Z2620,Z2620⟩,⟨Z3663,Z7308,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3911 u90 90),(R Z7757 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z4851 u76 76) u109 109),Z1054,Z1054⟩,⟨Z1957,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6754 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4130 u84 84) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,(R Z4955 u91 91),Z1196,Z1196⟩,⟨Z2164,(R Z5625 u109 109),Z2164,Z2164⟩,⟨(R u126 Z3306 126),Z6911,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z561,(R Z4346 u91 91),Z561,Z561⟩,⟨Z1564,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1564,Z1564⟩,⟨(R Z2476 u16 16),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2476 u16 16),(R Z2476 u16 16)⟩,⟨Z3521,(R Z7133 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4683 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5265 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2658,(R Z6410 u28 28),Z2658,Z2658⟩,⟨Z3715,Z7496,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R Z7568 u28 28),(R u1 Z16 1)⟩,⟨Z877,(R (R Z4747 u76 76) u117 117),Z877,Z877⟩,⟨(R u100 Z1855 100),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6522,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4009 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R (R Z4885 u76 76) u117 117),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z5467 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3079,Z6807,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z418 65),Z4214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5017 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u43 Z2245 43),(R (R Z5735 u56 56) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3373,(R Z6993 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z657,(R (R Z4458 u56 56) u120 120),Z657,Z657⟩,⟨Z1641,(R (R Z5167 u84 84) u109 109),Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z6010,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7204,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,Z7616,(R u65 Z33 65)⟩,⟨Z924,(R Z4778 u76 76),Z924,Z924⟩,⟨Z1871,(R Z5346 u90 90),Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),Z6630,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z298,(R (R (R Z4040 u56 56) u76 76) u120 120),Z298,Z298⟩,⟨Z1127,(R Z4911 u84 84),Z1127,Z1127⟩,⟨Z2058,(R (R Z5495 u91 91) u117 117),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z454,(R Z4260 u90 90),Z454,Z454⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5059 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2308,Z5772,Z2308,Z2308⟩,⟨Z3425,(R Z7043 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),Z4562,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5194 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,Z6094,Z2586,Z2586⟩,⟨Z3620,(R Z7251 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7734 u28 28),(R u65 Z65 65)⟩,⟨Z977,(R (R Z4806 u76 76) u91 91),Z977,Z977⟩,⟨Z1931,(R (R Z5390 u90 90) u109 109),Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6735,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4092 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z4935,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5561 u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u127 Z3255 127),(R Z6891 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z499,(R Z4314 u91 91),Z499,Z499⟩,⟨(R Z1499 u125 125),(R (R Z5086 u84 84) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2368 62),(R Z5826 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4636 u109 109) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1736 u36 36),(R Z5220 u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2635,Z6358,Z2635,Z2635⟩,⟨Z3675,(R Z7322 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3962 u56 56) u120 120),(R Z7764 u28 28),Z141⟩,⟨(R Z1073 u117 117),(R (R Z4855 u76 76) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,(R Z5420 u91 91),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6760,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4150 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u110 110),(R (R Z5640 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3321,(R Z6922 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4359 u56 56) u91 91) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1579 u63 63),(R Z5121 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3530,Z7141,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4700 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R Z5273 u117 117),Z1763,Z1763⟩,⟨Z2662,Z6422,Z2662,Z2662⟩,⟨Z3729,Z7508,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7584,(R u65 Z20 65)⟩,⟨Z884,(R (R (R Z4752 u76 76) u84 84) u90 90),Z884,Z884⟩,⟨(R u100 Z1859 100),(R (R Z5317 u90 90) u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2741,(R Z6542 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z269,(R (R Z4017 u76 76) u109 109),Z269,Z269⟩,⟨Z1112,(R (R Z4890 u76 76) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2013 71),(R Z5471 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6814,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4226,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R Z5030 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2252 43),(R (R Z5740 u56 56) u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3380,Z7010,Z3380,Z3380⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4515,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),(R Z5172 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),Z6026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R Z7633 u28 28),(R u1 Z37 1)⟩,⟨Z940,(R (R (R Z4784 u76 76) u90 90) u91 91),Z940,Z940⟩,⟨Z1893,(R (R Z5365 u90 90) u109 109),Z1893,Z1893⟩,⟨(R (R Z2850 u56 56) u63 63),Z6650,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4059 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2071,Z2071⟩,⟨(R u62 Z3191 62),Z6864,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z460,(R (R Z4283 u90 90) u109 109),Z460,Z460⟩,⟨Z1464,(R Z5066 u84 84),Z1464,Z1464⟩,⟨Z2319,(R (R Z5780 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3437,Z7049,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4570,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),(R (R Z5200 u90 90) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,(R Z6130 u28 28),Z2605,Z2605⟩,⟨Z3637,(R Z7255 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7743 u28 28),(R u65 Z69 65)⟩,⟨Z986,(R Z4819 u76 76),Z986,Z986⟩,⟨Z1940,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1940,Z1940⟩,⟨(R u121 Z2951 121),Z6739,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4104,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z4944 u90 90) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2147,(R Z5573 u117 117),Z2147,Z2147⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6895,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z514,(R Z4330 u91 91),Z514,Z514⟩,⟨(R u126 Z1541 126),(R (R Z5095 u84 84) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2408 43),(R (R Z5833 u109 109) u117 117),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3501,(R Z7118 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z804 80),(R Z4658 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1743,Z5241,Z1743,Z1743⟩,⟨Z2645,Z6374,Z2645,Z2645⟩,⟨Z3691,Z7337,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3978 u76 76) u84 84),Z7824,(R Z164 u36 36)⟩,⟨Z1079,(R Z4862 u76 76),Z1079,Z1079⟩,⟨(R Z1975 u110 110),(R (R Z5427 u91 91) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4166 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1229 u84 84),Z4974,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2191 43),Z5710,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3327,Z6953,Z3327,Z3327⟩⟩,⟨⟨Z621,Z4379,Z621,Z621⟩,⟨(R u127 Z1594 127),(R (R Z5140 u84 84) u109 109),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u80 Z2490 80),(R (R Z5866 u56 56) u120 120),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3547,Z7158,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R Z4714 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1797 100),(R Z5287 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2666,Z6438,Z2666,Z2666⟩,⟨Z3738,Z7518,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7527 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z4734 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),Z5293,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2687 u36 36) u56 56),Z6486,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3988 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R Z4876 u76 76) u109 109),Z1095,Z1095⟩,⟨(R u7 Z1986 7),(R (R Z5456 u91 91) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6793,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z387,(R (R (R Z4179 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨Z1235,Z5006,Z1235,Z1235⟩,⟨(R u43 Z2200 43),(R Z5726 u109 109),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3351,Z6975,Z3351,Z3351⟩⟩,⟨⟨Z637,(R Z4392 u109 109),Z637,Z637⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5146 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3566,Z7175,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1864 100),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2781 62),(R Z6562 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z291,(R Z4026 u76 76),Z291,Z291⟩,⟨Z1118,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3117,Z6832,Z3117,Z3117⟩⟩,⟨⟨Z440,(R (R Z4244 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z5043 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2268 u36 36),(R (R Z5750 u56 56) u120 120),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3388,Z7025,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4543 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2567,Z6050,Z2567,Z2567⟩,⟨Z3613,Z7234,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7691 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4793 u76 76) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5374 u90 90) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6698,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4068,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z4926,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5534 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6878,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4294 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1484,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1484,Z1484⟩,⟨(R u62 Z2356 62),(R Z5818 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R Z7085 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),Z4582,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5211 u91 91),Z1712,Z1712⟩,⟨Z2612,(R Z6194 u28 28),Z2612,Z2612⟩,⟨Z3649,Z7279,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7753 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4833 u76 76),Z1044,Z1044⟩,⟨Z1951,(R (R Z5404 u90 90) u117 117),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6751,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4124 u84 84),Z334,Z334⟩,⟨Z1184,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1184,Z1184⟩,⟨Z2159,Z5601,Z2159,Z2159⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6900,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z548,(R (R Z4340 u91 91) u109 109),Z548,Z548⟩,⟨Z1554,(R (R Z5100 u84 84) u91 91),Z1554,Z1554⟩,⟨Z2454,(R Z5843 u117 117),Z2454,Z2454⟩,⟨Z3515,(R Z7130 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4665,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1751 100),Z5261,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2655,Z6402,Z2655,Z2655⟩,⟨Z3710,Z7490,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7535,(R u1 Z13 1)⟩,⟨Z869,(R Z4744 u76 76),Z869,Z869⟩,⟨(R u100 Z1852 100),(R Z5299 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2695 100),Z6510,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3995 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4881 u76 76) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5462 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6801,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4192 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z5013 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2213 43),Z5732,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3357,(R Z6982 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4412 u56 56) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u80 Z1638 80),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2521 57),Z5998,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7186,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R Z7595 u28 28),(R u65 Z30 65)⟩,⟨Z917,(R Z4774 u76 76),Z917,Z917⟩,⟨(R u100 Z1868 100),(R Z5341 u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2815 126),Z6614,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,(R (R Z4036 u76 76) u117 117),Z295,Z295⟩,⟨Z1124,(R (R Z4905 u84 84) u90 90),Z1124,Z1124⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z5490 u91 91) u117 117),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3121,(R Z6842 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z450,(R (R Z4255 u90 90) u91 91),Z450,Z450⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u100 Z2285 100),(R Z5766 u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3417,Z7040,Z3417,Z3417⟩⟩,⟨⟨Z705,(R Z4558 u109 109),Z705,Z705⟩,⟨(R u1 Z1675 1),(R (R Z5188 u84 84) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2581,Z6074,Z2581,Z2581⟩,⟨Z3617,(R Z7248 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7696 u28 28),(R u65 Z62 65)⟩,⟨Z973,(R (R Z4797 u76 76) u90 90),Z973,Z973⟩,⟨Z1925,(R (R Z5378 u90 90) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2943 57),Z6725,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z4932,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5544,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u127 Z3244 127),Z6888,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1496 u125 125),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2364 62),(R Z5823 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,Z7093,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R Z4626 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5217 u91 91),Z1729,Z1729⟩,⟨Z2623,Z6245,Z2623,Z2623⟩,⟨Z3665,Z7309,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3915 u91 91),(R Z7759 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R Z4852 u76 76),Z1060,Z1060⟩,⟨Z1960,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1960,Z1960⟩,⟨(R (R u121 Z2964 121) u125 125),Z6755,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4131 u84 84) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R Z4956 u91 91),Z1203,Z1203⟩,⟨Z2166,(R (R Z5628 u109 109) u117 117),Z2166,Z2166⟩,⟨Z3317,Z6918,Z3317,Z3317⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4350 u91 91),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1574,(R Z5113 u84 84),Z1574,Z1574⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5848 u117 117),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3524,(R Z7134 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4684 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z5266,Z1756,Z1756⟩,⟨Z2659,(R Z6411 u28 28),Z2659,Z2659⟩,⟨Z3716,Z7497,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7578 u28 28),(R u1 Z17 1)⟩,⟨Z879,(R (R (R Z4748 u56 56) u76 76) u120 120),Z879,Z879⟩,⟨(R u100 Z1856 100),(R Z5308 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2725,Z6526,Z2725,Z2725⟩⟩,⟨⟨Z247,(R Z4010 u76 76),Z247,Z247⟩,⟨Z1107,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1107,Z1107⟩,⟨(R u71 Z2007 71),(R Z5468 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3092 u64 64),(R Z6808 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4215,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R (R Z5018 u56 56) u120 120),Z1296,Z1296⟩,⟨(R u43 Z2246 43),Z5736,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3375,(R Z6995 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4459 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1642 80),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2541 121),Z6014,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7205 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7625,(R u65 Z34 65)⟩,⟨Z926,(R (R Z4780 u76 76) u117 117),Z926,Z926⟩,⟨Z1873,(R Z5347 u90 90),Z1873,Z1873⟩,⟨Z2825,Z6638,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R Z4042 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1128,(R Z4914 u84 84),Z1128,Z1128⟩,⟨(R u100 Z2061 100),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6846 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z455,(R Z4274 u90 90),Z455,Z455⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5060 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z5775 u117 117),Z2310,Z2310⟩,⟨Z3427,Z7044,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4564,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5195 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,Z6114,Z2590,Z2590⟩,⟨Z3632,(R Z7252 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7737 u28 28),(R u65 Z66 65)⟩,⟨Z980,(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),Z980,Z980⟩,⟨Z1934,(R (R Z5391 u90 90) u109 109),Z1934,Z1934⟩,⟨(R u57 Z2947 57),Z6736,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4095,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z4937 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R (R Z5562 u109 109) u117 117),Z2136,Z2136⟩,⟨(R u127 Z3257 127),Z6892,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u43 Z500 43),(R Z4316 u91 91),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u126 Z1530 126),(R (R Z5088 u84 84) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2401,Z2401⟩,⟨Z3491,Z7105,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1738 u36 36),Z5229,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2637,Z6359,Z2637,Z2637⟩,⟨Z3677,Z7325,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z155,Z3967,(R Z7765 u28 28),Z155⟩,⟨(R Z1075 u117 117),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1971 u110 110),(R Z5421 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6761,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4158 u84 84) u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1208 u56 56),(R Z4964 u91 91),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2186,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2186,Z2186⟩,⟨Z3322,Z6925,Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R (R Z4360 u56 56) u91 91) u120 120),Z599,Z599⟩,⟨(R u127 Z1583 127),(R (R Z5123 u84 84) u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2485,(R Z5858 u117 117),Z2485,Z2485⟩,⟨Z3531,Z7146,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z830 1),Z4701,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,(R (R Z5274 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2663,Z6426,Z2663,Z2663⟩,⟨Z3733,Z7510,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7586,(R u65 Z21 65)⟩,⟨Z887,(R (R Z4754 u76 76) u84 84),Z887,Z887⟩,⟨(R u100 Z1860 100),(R (R (R Z5319 u90 90) u91 91) u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2744,(R Z6546 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z270,(R (R Z4018 u76 76) u109 109),Z270,Z270⟩,⟨Z1113,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R (R Z5481 u91 91) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3106,Z6816,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,(R (R Z5744 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z679 80),(R Z4522 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1652 80),(R Z5173 u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2556 u117 117),Z6029,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3606,Z7220,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,Z7641,(R u1 Z38 1)⟩,⟨Z942,(R (R Z4788 u76 76) u90 90),Z942,Z942⟩,⟨Z1894,(R Z5366 u90 90),Z1894,Z1894⟩,⟨(R u127 Z2868 127),Z6658,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4060 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R Z4919 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2074 100),(R Z5501 u91 91),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6866,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4284 u90 90) u109 109),Z462,Z462⟩,⟨(R Z1469 u30 30),(R Z5068 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2320,Z2320⟩,⟨Z3439,Z7055,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4575 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),(R Z5201 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6142,Z2607,Z2607⟩,⟨Z3641,(R Z7256 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7748 u28 28),(R u65 Z70 65)⟩,⟨Z989,(R Z4820 u76 76),Z989,Z989⟩,⟨Z1945,(R (R Z5395 u90 90) u109 109),Z1945,Z1945⟩,⟨(R u121 Z2952 121),Z6742,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4108 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z4945 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2149,(R (R Z5574 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6896,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4331 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 Z1542 126),(R (R Z5096 u84 84) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u43 Z2412 43),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4660 u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1744,(R Z5243 u117 117),Z1744,Z1744⟩,⟨Z2646,Z6378,Z2646,Z2646⟩,⟨Z3694,(R Z7353 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z3980 u76 76) u84 84),Z7830,(R Z165 u36 36)⟩,⟨Z1082,(R Z4863 u76 76),Z1082,Z1082⟩,⟨(R Z1976 u110 110),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3018,Z6770,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4172 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4975 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u43 Z2194 43),(R Z5713 u117 117),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3328,Z6955,Z3328,Z3328⟩⟩,⟨⟨Z625,Z4380,Z625,Z625⟩,⟨(R u127 Z1595 127),(R Z5141 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u80 Z2498 80),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3550,Z7159,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R Z4716 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R (R Z5288 u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩,⟨Z3739,Z7520,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7528 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z4735 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1849 100),(R Z5294 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z6494 u28 28),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3990 u76 76) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z4877 u76 76) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5457 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z6795,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5008 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2204 43),(R (R Z5728 u109 109) u117 117),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩,⟨⟨Z646,Z4396,Z646,Z646⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5150 u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z5978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7178 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R Z7592 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4766 u76 76) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1865 100),(R (R Z5325 u90 90) u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 Z2789 62),(R Z6566 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,(R Z4030 u76 76),Z292,Z292⟩,⟨Z1119,(R (R Z4899 u76 76) u117 117),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R (R Z5486 u91 91) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3118,Z6835,Z3118,Z3118⟩⟩,⟨⟨Z443,Z4246,Z443,Z443⟩,⟨(R Z1365 u28 28),(R (R Z5044 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2279 100),(R Z5761 u109 109),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3390,Z7026,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4544 u56 56) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1668 1),(R Z5181 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2570,Z6058,Z2570,Z2570⟩,⟨Z3614,(R Z7238 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R Z7692 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4794 u76 76) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5375 u90 90),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6702,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4078,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z4927,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z5537,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3206 126),Z6884,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4296 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1485,(R (R Z5074 u84 84) u90 90),Z1485,Z1485⟩,⟨(R u62 Z2358 62),(R (R Z5819 u109 109) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,Z7088,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z4584,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1717,(R Z5212 u91 91),Z1717,Z1717⟩,⟨Z2613,(R Z6195 u28 28),Z2613,Z2613⟩,⟨Z3651,Z7283,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3895 u76 76),(R Z7754 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R (R Z4834 u76 76) u117 117),Z1046,Z1046⟩,⟨Z1953,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1953,Z1953⟩,⟨(R u121 Z2961 121),Z6752,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4126 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R Z4950 u90 90),Z1193,Z1193⟩,⟨Z2161,(R (R Z5605 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u126 Z3302 126),Z6905,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z550,(R Z4342 u91 91),Z550,Z550⟩,⟨Z1556,(R Z5109 u84 84),Z1556,Z1556⟩,⟨Z2459,(R (R Z5844 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3517,(R Z7131 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4667,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u100 Z1752 100),Z5262,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2656,Z6406,Z2656,Z2656⟩,⟨Z3712,(R Z7491 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7559,(R u1 Z14 1)⟩,⟨Z873,(R Z4745 u76 76),Z873,Z873⟩,⟨(R u100 Z1853 100),(R (R Z5300 u56 56) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2700 100),Z6514,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3996 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z4883 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z5465 u91 91) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6802,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4199,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5015,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩,⟨⟨(R Z651 u109 109),Z4414,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1639,(R Z5155 u84 84),Z1639,Z1639⟩,⟨(R u57 Z2522 57),Z6002,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7202,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R Z7596 u28 28),(R u65 Z31 65)⟩,⟨Z919,(R (R Z4776 u76 76) u109 109),Z919,Z919⟩,⟨(R u100 Z1869 100),(R (R Z5344 u90 90) u109 109),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u126 Z2816 126),Z6622,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,(R (R (R Z4038 u56 56) u76 76) u120 120),Z296,Z296⟩,⟨Z1125,(R (R Z4906 u84 84) u91 91),Z1125,Z1125⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3123,(R Z6843 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z452,(R (R Z4256 u90 90) u91 91),Z452,Z452⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5054 u56 56) u120 120),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5768,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3420,Z7041,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z716 7),(R Z4559 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2582,Z6078,Z2582,Z2582⟩,⟨Z3618,(R Z7249 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z7715,(R u65 Z63 65)⟩,⟨Z974,(R (R Z4803 u76 76) u91 91),Z974,Z974⟩,⟨Z1928,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2944 57),Z6731,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4090 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z4933 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5547 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3247 127),Z6889,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4306 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),(R (R Z5082 u84 84) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2365 62),(R (R Z5824 u109 109) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z787 80),(R Z4630 u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1734 u36 36),(R (R Z5218 u91 91) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2629,Z6350,Z2629,Z2629⟩,⟨Z3668,(R Z7310 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,(R Z7761 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z4853 u76 76),Z1070,Z1070⟩,⟨Z1963,(R (R Z5413 u90 90) u117 117),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6757,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4136 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u56 56),(R (R Z4958 u91 91) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2177,(R (R (R Z5629 u56 56) u109 109) u120 120),Z2177,Z2177⟩,⟨Z3318,Z6919,Z3318,Z3318⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4356 u91 91) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1577 u63 63),(R Z5116 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5850 u56 56) u120 120),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3525,(R Z7135 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4698 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1757,Z5270,Z1757,Z1757⟩,⟨Z2660,Z6414,Z2660,Z2660⟩,⟨Z3718,Z7499,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7581,(R u1 Z18 1)⟩,⟨Z881,(R Z4749 u76 76),Z881,Z881⟩,⟨(R u100 Z1857 100),(R (R Z5310 u56 56) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2735,Z6530,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4011 u76 76),Z267,Z267⟩,⟨Z1108,(R Z4887 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R (R Z5469 u91 91) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6811,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4222 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5019,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2248 43),Z5738,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3376,(R Z6996 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4460 u56 56) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2542 121),Z6018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z7211,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7627,Z35⟩,⟨Z935,(R (R (R Z4781 u56 56) u76 76) u120 120),Z935,Z935⟩,⟨Z1876,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1876,Z1876⟩,⟨(R Z2848 u56 56),Z6642,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4052 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z4915 u84 84),Z1129,Z1129⟩,⟨(R u100 Z2067 100),(R Z5497 u91 91),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 Z3181 62),(R Z6847 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z456,(R Z4275 u90 90),Z456,Z456⟩,⟨Z1447,(R Z5062 u84 84),Z1447,Z1447⟩,⟨Z2316,(R (R Z5776 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3428,Z7046,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4566,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5197 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z6118,Z2599,Z2599⟩,⟨Z3633,(R Z7253 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R Z7739 u28 28),(R u65 Z67 65)⟩,⟨Z982,(R Z4815 u76 76),Z982,Z982⟩,⟨Z1935,(R (R Z5392 u90 90) u109 109),Z1935,Z1935⟩,⟨(R u57 Z2948 57),Z6737,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4099,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z4941 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R (R (R Z5563 u56 56) u109 109) u120 120),Z2140,Z2140⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6893,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u43 Z503 43),(R Z4325 u91 91),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u126 Z1535 126),(R (R Z5091 u84 84) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2402 43),(R Z5830 u109 109),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3498,(R Z7108 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z799 80),Z4650,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1739 100),(R Z5231 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2638,(R Z6362 u28 28),Z2638,Z2638⟩,⟨Z3689,Z7328,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z162,(R Z3974 u76 76),(R Z7766 u28 28),Z162⟩,⟨Z1076,(R Z4857 u76 76),Z1076,Z1076⟩,⟨(R Z1972 u110 110),(R Z5424 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6762,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4162 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z4968,Z1210,Z1210⟩,⟨(R Z2187 u110 110),(R (R Z5650 u56 56) u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3323,Z6926,Z3323,Z3323⟩⟩,⟨⟨Z609,(R Z4362 u91 91),Z609,Z609⟩,⟨(R u127 Z1588 127),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u80 Z2487 80),(R (R Z5860 u56 56) u120 120),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3545,Z7147,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1779 43),Z5275,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2664,Z6430,Z2664,Z2664⟩,⟨Z3735,(R Z7512 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R Z7588 u28 28),(R u65 Z22 65)⟩,⟨Z897,(R (R Z4758 u76 76) u84 84),Z897,Z897⟩,⟨(R u100 Z1861 100),(R (R Z5320 u90 90) u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2772,(R Z6550 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z288,(R (R Z4019 u76 76) u109 109),Z288,Z288⟩,⟨Z1114,(R Z4892 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R Z5482 u91 91) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R Z6819 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z430 65),Z4230,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5034 u109 109),Z1358,Z1358⟩,⟨Z2255,Z5745,Z2255,Z2255⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z680 80),(R Z4524 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1654,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1654,Z1654⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3609,Z7223,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R Z7643 u28 28),(R u1 Z39 1)⟩,⟨Z943,(R (R Z4789 u76 76) u90 90),Z943,Z943⟩,⟨Z1898,(R (R Z5369 u90 90) u117 117),Z1898,Z1898⟩,⟨(R u127 Z2869 127),Z6666,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4063 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4921 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),Z6867,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z464,(R Z4286 u90 90),Z464,Z464⟩,⟨(R Z1470 u30 30),(R (R Z5069 u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,(R Z5784 u117 117),Z2321,Z2321⟩,⟨Z3441,(R Z7058 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4576 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5204 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6162,Z2608,Z2608⟩,⟨Z3642,Z7261,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R Z7750 u28 28),(R u65 Z71 65)⟩,⟨(R Z994 u28 28),(R (R Z4822 u76 76) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1948,(R (R Z5399 u90 90) u117 117),Z1948,Z1948⟩,⟨(R u121 Z2953 121),Z6746,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4111 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z4946 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,(R Z5577 u117 117),Z2151,Z2151⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6897,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4332 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5097 u84 84) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2435 127),Z5838,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3505,Z7126,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4662 u56 56) u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1746,(R (R Z5244 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2649,Z6386,Z2649,Z2649⟩,⟨Z3696,(R Z7358 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z3982 u76 76),Z7831,(R Z166 u36 36)⟩,⟨Z1086,(R (R Z4864 u76 76) u117 117),Z1086,Z1086⟩,⟨Z1977,(R Z5429 u91 91),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z6772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4176 u84 84) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4976 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u43 Z2195 43),(R (R Z5714 u56 56) u120 120),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3333,Z6957,Z3333,Z3333⟩⟩,⟨⟨Z626,Z4382,Z626,Z626⟩,⟨(R Z1600 u91 91),(R Z5142 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u80 Z2499 80),Z5954,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3551,Z7163,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4722 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1845 100),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2670,Z6446,Z2670,Z2670⟩,⟨Z3741,(R Z7524 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7529 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R (R Z4736 u76 76) u91 91),Z859,Z859⟩,⟨(R u100 Z1850 100),(R (R Z5295 u56 56) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2690 u36 36),Z6502,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3992 u76 76) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R (R Z5460 u91 91) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6796 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4182 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5009 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2207 43),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3353,Z6979,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u109 109),Z4399,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1635 80),(R Z5151 u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2512 57),Z5986,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7179,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R Z7593 u28 28),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z4768 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1866 100),(R (R Z5336 u90 90) u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2790 62),Z6574,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,(R Z4032 u76 76),Z293,Z293⟩,⟨Z1121,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1121,Z1121⟩,⟨Z2030,(R Z5488 u91 91),Z2030,Z2030⟩,⟨Z3119,Z6837,Z3119,Z3119⟩⟩,⟨⟨Z444,Z4248,Z444,Z444⟩,⟨(R Z1366 u28 28),Z5045,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2280,(R (R Z5764 u109 109) u117 117),Z2280,Z2280⟩,⟨Z3413,Z7037,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z692 80),Z4546,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1669 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2573,Z6059,Z2573,Z2573⟩,⟨Z3615,Z7244,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7693 u28 28),(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5376 u90 90),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z6710,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4082,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z4929 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5539 u56 56) u120 120),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 Z3208 126),Z6885,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4300 u90 90) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5075 u84 84) u90 90),Z1487,Z1487⟩,⟨(R u62 Z2360 62),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3449,Z7091,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R Z4623 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,(R Z5215 u91 91),Z1718,Z1718⟩,⟨Z2619,Z6206,Z2619,Z2619⟩,⟨Z3661,Z7287,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),(R Z7755 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1051,Z1051⟩,⟨Z1954,(R Z5406 u90 90),Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6753,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4128 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1194,(R Z4952 u91 91),Z1194,Z1194⟩,⟨Z2162,(R (R Z5614 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u126 Z3303 126),(R Z6907 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z555,(R Z4344 u91 91),Z555,Z555⟩,⟨Z1559,(R (R Z5111 u84 84) u117 117),Z1559,Z1559⟩,⟨(R Z2475 u64 64),Z5845,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3519,(R Z7132 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z811,Z4668,Z811,Z811⟩,⟨(R u100 Z1753 100),(R Z5264 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2657,(R Z6409 u28 28),Z2657,Z2657⟩,⟨Z3713,Z7494,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7561,(R u1 Z15 1)⟩,⟨Z875,(R Z4746 u76 76),Z875,Z875⟩,⟨(R u100 Z1854 100),Z5301,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2706 100),Z6518,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4008 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z4884 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5466 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6804,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5016,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2243 43),(R Z5734 u117 117),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3372,Z6990,Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4440 u109 109),Z652,Z652⟩,⟨(R u80 Z1640 80),(R (R Z5165 u84 84) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2524 57),Z6006,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z7203,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7615,(R u65 Z32 65)⟩,⟨Z921,(R Z4777 u76 76),Z921,Z921⟩,⟨(R u100 Z1870 100),(R Z5345 u90 90),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u126 Z2818 126),Z6626,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,(R (R (R Z4039 u56 56) u76 76) u120 120),Z297,Z297⟩,⟨Z1126,(R Z4910 u84 84),Z1126,Z1126⟩,⟨(R u100 Z2057 100),(R Z5492 u91 91),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z453,(R Z4258 u90 90),Z453,Z453⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5058 u84 84) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2304,(R (R Z5771 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3422,Z7042,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R Z4560 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R Z5193 u90 90) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6086,Z2585,Z2585⟩,⟨Z3619,(R Z7250 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,Z7725,(R u65 Z64 65)⟩,⟨Z976,(R (R (R Z4805 u76 76) u91 91) u109 109),Z976,Z976⟩,⟨Z1929,(R Z5380 u90 90),Z1929,Z1929⟩,⟨(R u57 Z2945 57),Z6734,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4091 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z4934 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z5548 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3254 127),Z6890,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u43 Z497 43),(R Z4308 u90 90),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R Z1498 u125 125),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2367 62),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,(R Z7097 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4634 u109 109) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1735 u36 36),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,Z6354,Z2632,Z2632⟩,⟨Z3670,Z7316,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R Z7763 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z4854 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6759,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4148 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z4959 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u110 110),(R (R Z5635 u56 56) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4358 u56 56) u91 91) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1578 u63 63),(R Z5117 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5854 u56 56) u120 120),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3527,(R Z7136 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4699 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5271,Z1758,Z1758⟩,⟨Z2661,Z6418,Z2661,Z2661⟩,⟨Z3719,Z7506,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,Z7583,(R u65 Z19 65)⟩,⟨Z882,(R (R Z4751 u76 76) u84 84),Z882,Z882⟩,⟨(R u100 Z1858 100),(R (R Z5314 u90 90) u91 91),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2740,(R Z6538 u28 28),Z2740,Z2740⟩⟩,⟨⟨Z268,(R Z4012 u76 76),Z268,Z268⟩,⟨Z1109,(R Z4889 u76 76),Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6813,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4224 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5029 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2249 43),(R Z5739 u117 117),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3378,(R Z6997 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z677 u30 30),Z4514,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1646 80),(R (R Z5170 u84 84) u109 109),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2547 121),Z6022,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,Z7628,(R u1 Z36 1)⟩,⟨Z938,(R Z4782 u76 76),Z938,Z938⟩,⟨Z1879,(R Z5363 u90 90),Z1879,Z1879⟩,⟨(R (R Z2849 u56 56) u63 63),Z6646,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4058 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R Z4917 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),(R (R Z5499 u91 91) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 Z3182 62),Z6852,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z459,(R Z4276 u90 90),Z459,Z459⟩,⟨Z1461,(R Z5063 u84 84),Z1461,Z1461⟩,⟨Z2318,Z5777,Z2318,Z2318⟩,⟨Z3433,Z7047,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),Z4567,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5198 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6126,Z2602,Z2602⟩,⟨Z3635,(R Z7254 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R Z7742 u28 28),(R u65 Z68 65)⟩,⟨Z983,(R (R Z4818 u76 76) u109 109),Z983,Z983⟩,⟨Z1937,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2949 121),(R Z6738 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4100,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z4942 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2141,(R (R Z5569 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6894,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u43 Z512 43),(R Z4327 u91 91),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u126 Z1536 126),(R (R Z5092 u84 84) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2405,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2405,Z2405⟩,⟨Z3500,Z7114,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z800 80),Z4654,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1740 100),(R (R Z5232 u56 56) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2642,Z6370,Z2642,Z2642⟩,⟨Z3690,(R Z7333 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3976 u76 76),(R Z7768 u28 28),(R Z163 u36 36)⟩,⟨Z1077,(R (R Z4860 u76 76) u109 109),Z1077,Z1077⟩,⟨(R Z1974 u110 110),(R Z5425 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6766,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4164 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z4971 u109 109),Z1222,Z1222⟩,⟨(R Z2188 u110 110),(R Z5709 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3326,Z6931,Z3326,Z3326⟩⟩,⟨⟨Z620,(R Z4364 u91 91),Z620,Z620⟩,⟨(R u127 Z1589 127),(R Z5138 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u80 Z2489 80),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3546,Z7156,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u36 36),(R Z5285 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z6434,Z2665,Z2665⟩,⟨Z3737,Z7515,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R Z7589 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4762 u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1862 100),(R (R Z5321 u90 90) u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2777 62),(R Z6554 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z289,(R (R Z4020 u76 76) u109 109),Z289,Z289⟩,⟨Z1115,(R (R Z4894 u76 76) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R (R Z5483 u91 91) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3114,Z6825,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),Z5036,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2258,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2258,Z2258⟩,⟨Z3385,Z7023,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z681 80),Z4528,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1659,(R Z5176 u84 84),Z1659,Z1659⟩,⟨Z2563,Z6031,Z2563,Z2563⟩,⟨Z3610,Z7224,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R Z7648 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1919 u109 109),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6670,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4064 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z4922 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R (R Z5504 u91 91) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6874,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z473,(R Z4288 u90 90),Z473,Z473⟩,⟨(R Z1472 u30 30),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),(R (R Z5786 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z7082,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4579 u56 56) u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6178,Z2610,Z2610⟩,⟨Z3644,Z7262,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7751 u28 28),Z88⟩,⟨Z1023,(R (R (R Z4823 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨Z1949,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1949,Z1949⟩,⟨(R u121 Z2955 121),Z6748,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4112 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z4947 u90 90),Z1182,Z1182⟩,⟨Z2154,(R (R Z5584 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6898,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4338 u91 91) u109 109),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1547 u90 90),(R (R (R Z5098 u84 84) u91 91) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 Z2437 127),(R (R Z5840 u56 56) u120 120),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3506,(R Z7128 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4663 u56 56) u120 120),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1749 100),Z5258,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2651,Z6394,Z2651,Z2651⟩,⟨Z3707,(R Z7360 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3985 u76 76) u90 90),Z7849,(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R (R Z5435 u91 91) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6773,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5002,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u43 Z2196 43),Z5715,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3337,(R Z6961 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z628,Z4384,Z628,Z628⟩,⟨Z1606,(R (R Z5144 u84 84) u117 117),Z1606,Z1606⟩,⟨(R u80 Z2500 80),Z5958,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3563,Z7168,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4723 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),(R Z5290 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2675,Z6450,Z2675,Z2675⟩,⟨Z3756,(R Z7525 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33940 ok33940)
