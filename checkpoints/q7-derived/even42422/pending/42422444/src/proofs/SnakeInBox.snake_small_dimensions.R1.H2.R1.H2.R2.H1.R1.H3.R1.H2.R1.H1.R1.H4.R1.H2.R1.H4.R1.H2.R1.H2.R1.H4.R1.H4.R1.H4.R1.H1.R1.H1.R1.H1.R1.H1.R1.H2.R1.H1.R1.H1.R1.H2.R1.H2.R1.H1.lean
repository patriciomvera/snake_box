import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32997 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 882802292242808880) (lf 155653)) (node (lf 125355399856260) (lf 1144037459110920203) (lf 909834889216999492) (lf 125355399856260)) (node (lf 58829040083011) (lf 900814489111822380) (lf 58829040083011) (lf 58829040083011)) (node (lf 130307430383788) (lf 1026932871938097228) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1138699) (lf 11543085067) (lf 108860778528776) (lf 1138699)) (node (lf 11879702695) (lf 10469670940) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 1117004865827602484) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986667575) (lf 1035947768177016922) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 102258474123275) (lf 909828289194442764) (lf 1812111379)) (node (lf 12953559227) (lf 136350985551916) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1144026463994478646) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 1130494775330652172) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 105560230330379) (lf 12349374500) (lf 6862900449933387776138)) (node (lf 97926681115941660810297348) (lf 136353133035596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132933) (lf 918839882871832640) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 16845684774) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3416479) (lf 138002669437008) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 702645111867277336) (lf 8560181070686570725444) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1144008871808499756) (lf 1679437) (lf 1679437)) (node (lf 7315529777) (lf 119852807929940) (lf 7315529777) (lf 7315529777))) (node (node (lf 95118293082253) (lf 13691347020) (lf 891813890416492552) (lf 95118293082253)) (node (lf 864788446912544912) (lf 85767544553500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 139646433148980) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410180968632) (lf 9372063007504822370404) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46732801155093) (lf 126452897726516) (lf 93468420816916) (lf 46732801155093)) (node (lf 106115691405471) (lf 12482723894) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701915) (lf 119853881704502) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 1130494775867523092) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 1026932871938015243) (lf 13154844740) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 17046683734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 981890278997311552) (lf 7986798631) (lf 7986798631)) (node (lf 3178821) (lf 1130494776941264932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 864774695634010123) (lf 1130517868967493702) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 83568521281560) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323589) (lf 9371972904725949218860) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 1035953265466703956) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 6125012663782550487052) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 1008892084881096732) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510272597) (lf 1144050653250650164) (lf 6510272597) (lf 6510272597)) (node (lf 2105581) (lf 1130480481410842632) (lf 2105581) (lf 2105581))) (node (node (lf 87421443301523) (lf 119856096297014) (lf 108861718052886) (lf 87421443301523)) (node (lf 21475369008) (lf 123157785346106) (lf 21475369008) (lf 21475369008)) (node (lf 1144036915530023070) (lf 8043645209526441345082) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244315) (lf 1103472078725873686) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 9329000532) (lf 7674611236765148987428) (lf 14966579351)) (node (lf 5436416071) (lf 15435907174) (lf 5436416071) (lf 5436416071)) (node (lf 7047258185) (lf 109956934828104) (lf 7047258185) (lf 7047258185)) (node (lf 3211601) (lf 1103478676869480486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 918820095219302428) (lf 6272523563778688778248) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1026904284635758616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 647243) (lf 1008911876090232884) (lf 647243) (lf 647243)) (node (lf 991349) (lf 123152416637014) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 94563637493771) (lf 114358605185036) (lf 1187857)) (node (lf 32439015923739) (lf 1116978477548781596) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967241) (lf 1026926274868150326) (lf 8120967241) (lf 8120967241)) (node (lf 141304358953151) (lf 1130507969201946632) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101165338640532) (lf 102260353220619) (lf 114359544709146) (lf 101165338640532)) (node (lf 13356277955) (lf 112163608428616) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 1008908577555529786) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 765696606900404250) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 1035947767908483083) (lf 936849888971980842) (lf 15235080355)) (node (lf 114912455614661) (lf 918828887084285996) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181262891) (lf 9150593976835685220424) (lf 7181262891) (lf 7181262891)) (node (lf 3514795) (lf 138001058709546) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 1130514568956166192) (lf 286739)) (node (lf 10846928735012479320070) (lf 1117019160754192486) (lf 936857586492899398) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 918828887621337132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1040487) (lf 981896876067078220) (lf 1040487) (lf 1040487))) (node (node (lf 614411) (lf 1138740) (lf 6493992579054663139336) (lf 614411)) (node (lf 12819226791) (lf 125354795368476) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 123151745450036) (lf 114912724066449) (lf 114912724066449)) (node (lf 139654621749478) (lf 9372063002007264231514) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 12013707411) (lf 112155286732811) (lf 7453376395475658784780) (lf 12013707411)) (node (lf 12953559197) (lf 12885426228) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675162) (lf 125351037141046) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 1130507969470382092) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539877081226) (lf 1035937874786959432) (lf 127554355527716) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 15033172052) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 1008911876090396736) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 2007224) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1130512370872401982) (lf 1335443)) (node (lf 102815948431523) (lf 112160387203096) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1116987273641639980) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 136347495612500) (lf 958547) (lf 958547))) (node (node (lf 112711552835717) (lf 1106006) (lf 7305766411889671651336) (lf 112711552835717)) (node (lf 3691421747) (lf 7527109337371195686940) (lf 3691421747) (lf 3691421747)) (node (lf 119860928987282) (lf 119853881704500) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007707) (lf 1144050653250650218) (lf 1007707) (lf 1007707))) (node (node (lf 86321931657349) (lf 139646432870411) (lf 108861583835156) (lf 86321931657349)) (node (lf 140200551866543) (lf 688182) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 1035951066443415606) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 134702523645972) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651824268) (lf 1144026463994478603) (lf 114361960628286) (lf 990895282651824268)) (node (lf 127007083520195) (lf 14630600794) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 1008911876761583680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 134702523777060) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 83572212547608) (lf 936859781019861066) (lf 13221568645)) (node (lf 97318390292645) (lf 837753097467379736) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 9372062976718496792620) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 126450951569492) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 17046683659) (lf 7305604284502109274124) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1144000075715477532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510272585) (lf 102260353220662) (lf 6510272585) (lf 6510272585)) (node (lf 2007261) (lf 1103466580228128776) (lf 2007261) (lf 2007261))) (node (node (lf 86871620378758) (lf 126453166161974) (lf 7674638250666331865110) (lf 86871620378758)) (node (lf 141300197695665) (lf 136351925076026) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212113) (lf 9371810782835944980538) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473693) (lf 1103478675795738646) (lf 3473693) (lf 3473693))) (node (node (lf 2617548835) (lf 119856096297046) (lf 7674638258362913259556) (lf 2617548835)) (node (lf 4899528713) (lf 17046683754) (lf 4899528713) (lf 4899528713)) (node (lf 128108608659657) (lf 109958277005384) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490133) (lf 1103489671985922086) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 85771235803164) (lf 7010429355525432049672) (lf 9739988966106397196292)) (node (lf 1433647) (lf 1008889885857857560) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 918844280247222324) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 1144039658134208598) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 94567328825388) (lf 7674584201973245181964) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 11543167020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 918844280247222326) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619838) (lf 1130512367248523272) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1269787) (lf 102261695397895) (lf 828755800259641370) (lf 1269787)) (node (lf 13624729795) (lf 125357748158536) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 8412697184591615311930) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 1130507970409906202) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 1144034160575987723) (lf 882806693846089776) (lf 1351717)) (node (lf 128106595147913) (lf 94565113970732) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742821) (lf 1035937872572366920) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 1103490771766001706) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1130517867491098672) (lf 1106053)) (node (lf 95668720124038) (lf 136348770959466) (lf 999913478834339920) (lf 95668720124038)) (node (lf 120410416455883) (lf 9150503889449974857772) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523669583) (lf 1026932872340865100) (lf 8523669583) (lf 8523669583))) (node (node (lf 1663115) (lf 12483387450) (lf 6494019600652427411464) (lf 1663115)) (node (lf 4362477613) (lf 7527046286976412385308) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 136347495596084) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956300009) (lf 1035951066711900256) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161207443) (lf 9328820276) (lf 5682272796012252938260) (lf 14161207443)) (node (lf 35738356244535) (lf 704564) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 123151745466422) (lf 15101305051) (lf 15101305051)) (node (lf 3416479) (lf 1103496267310956556) (lf 3416479) (lf 3416479))) (node (node (lf 1279038238836817932) (lf 1144024264971190283) (lf 107763548586026) (lf 1279038238836817932)) (node (lf 1026932878649893058) (lf 16643981396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 1144019866924777536) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 16845930564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1103509464806129726) (lf 1089541)) (node (lf 837765199746654346) (lf 125354526933016) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124497688531337228) (lf 981879283881033772) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974899) (lf 119853881704532) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 15033524320) (lf 8560172030501967134728) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 8486367050803601473564) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 123152416636980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056379) (lf 137999716098084) (lf 2056379) (lf 2056379))) (node (node (lf 83572884127876) (lf 109960223064118) (lf 8560054943508725055508) (lf 83572884127876)) (node (lf 1144019871287689374) (lf 15301640246) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140202833862815) (lf 125351439925302) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 1130514567077117972) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 119852807913483) (lf 114362363281476) (lf 6375596059)) (node (lf 1035937878814244998) (lf 126458870415456) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 1026926275271098432) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 1130512369127571492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 1103509465611436106) (lf 11074183301)) (node (lf 130303739125901) (lf 7084387477402337886232) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 5771804724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1144050653250650196) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 94561624227851) (lf 90169349013516) (lf 1695883)) (node (lf 16644571321) (lf 85769021210652) (lf 16644571321) (lf 16644571321)) (node (lf 5839069209) (lf 1035930175722176566) (lf 5839069209) (lf 5839069209)) (node (lf 1810621) (lf 1103472077786349576) (lf 1810621) (lf 1810621))) (node (node (lf 1677910037) (lf 136348770959414) (lf 8560226081394077073430) (lf 1677910037)) (node (lf 1153027620096901296) (lf 12885606464) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942032) (lf 9371864826031473524794) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 1130512368188047382) (lf 3195173) (lf 3195173))) (node (node (lf 3422904355) (lf 7114244107) (lf 855785095410728998) (lf 3422904355)) (node (lf 44535120437257) (lf 94563637559340) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1008916274136924232) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440987) (lf 1130514568285077542) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277830) (lf 1008892087766876188) (lf 7231799291609604079624) (lf 9740205143287027277830)) (node (lf 401455) (lf 1143997876692238360) (lf 401455) (lf 401455)) (node (lf 14966972619) (lf 1008916274136809524) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 139646433312854) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 828755799320117260) (lf 11879456909)) (node (lf 105015911276699) (lf 112161729380396) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002698) (lf 1144024264971190326) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067257) (lf 1103503963624030216) (lf 17249067257) (lf 17249067257))) (node (node (lf 85231410240267290920763402) (lf 900825483422728203) (lf 7674638252865355120666) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 139651399532616) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1035930175990972474) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 909811795379175450) (lf 3244337) (lf 3244337))) (node (node (lf 55528894275589) (lf 123154362876000) (lf 8191210149419573297200) (lf 55528894275589)) (node (lf 128107132035209) (lf 9371783753541599313964) (lf 128107132035209) (lf 128107132035209)) (node (lf 893005) (lf 1144024264971468872) (lf 893005) (lf 893005)) (node (lf 3359083) (lf 1130517867088445482) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 134703463465030) (lf 1597573)) (node (lf 1035923583015338118) (lf 7526974227183351070744) (lf 8560181067388035842110) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 1008900880974118956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 860241) (lf 9371981929517390020684) (lf 860241) (lf 860241))) (node (node (lf 81000833945388945089052676) (lf 13422878792) (lf 8191147077034557440008) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 9150359765465805717532) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 125351037157428) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 9372063005305799114848) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004465171) (lf 119856096297012) (lf 7305586274501646270484) (lf 29139004465171)) (node (lf 69823216672799) (lf 15435874356) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101304989) (lf 139646433148982) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 1130485979774369812) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 981896874993221643) (lf 108863462883376) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 15301640278) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 105560230510656) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473729) (lf 13959651408) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 774702701744422923) (lf 1130525565414785092) (lf 4630585349)) (node (lf 26941055131685) (lf 139648178307096) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 1008900881645305900) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 1035951066443415636) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 15435874315) (lf 8191291192222633558024) (lf 385041)) (node (lf 1387172460461703204) (lf 918820093004709916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5839052823) (lf 1117018059967332404) (lf 5839052823) (lf 5839052823)) (node (lf 2056429) (lf 138001460928574) (lf 2056429) (lf 2056429))) (node (node (lf 47832447000599) (lf 5771804683) (lf 8560145015501272629268) (lf 47832447000599)) (node (lf 1581121) (lf 17046683702) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 139646433312822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 1103509461987557396) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 125351037141003) (lf 127556637229126) (lf 10671579287)) (node (lf 44535120453701) (lf 126459138850916) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274597) (lf 1144019866924957760) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 1103503965503078436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 85765396856843) (lf 1103509466953613406) (lf 188423)) (node (lf 103915460010125) (lf 900803494129762328) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 139646432886836) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 119853881704534) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 900814492534374444) (lf 104463000387596) (lf 1433759)) (node (lf 1531963) (lf 1008892085552283676) (lf 1531963) (lf 1531963)) (node (lf 6510256153) (lf 105558753935414) (lf 6510256153) (lf 6510256153)) (node (lf 8523800639) (lf 1103478674856214536) (lf 8523800639) (lf 8523800639))) (node (node (lf 101715094462601) (lf 900822184887795723) (lf 104463939911706) (lf 101715094462601)) (node (lf 5033746499) (lf 126456722931776) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 102261695610938) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 1103509462121775126) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 1008926172358901850) (lf 7305703380186586021930) (lf 12013838499)) (node (lf 7047094345) (lf 94565113954348) (lf 7047094345) (lf 7047094345)) (node (lf 7315742795) (lf 9150566955237920948296) (lf 7315742795) (lf 7315742795)) (node (lf 3277151) (lf 1103509463195516966) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7379382255801213173892) (lf 1116978478823964700) (lf 90169080578056) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 10469425180) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 112155958018100) (lf 5436448841) (lf 5436448841)) (node (lf 8523800663) (lf 9150593986731289870426) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 8191120057635816423436) (lf 14027202705)) (node (lf 9224227824150620029082) (lf 123156845821996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825607806998102042) (lf 1026932871938015286) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018049) (lf 1130485979237498892) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 105558888153099) (lf 7674701303260138422298) (lf 102814874558611)) (node (lf 55530505183301) (lf 123158993305676) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 9372062984415078187066) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 1103509462390210586) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565637) (lf 1117015861950873696) (lf 882809992917844030) (lf 125905692565637)) (node (lf 1044949476249747592) (lf 8486367059599694495788) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315497005) (lf 112157300260940) (lf 7315497005) (lf 7315497005)) (node (lf 3285391) (lf 134702523875376) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 1103490772168654896) (lf 286725)) (node (lf 125355869642884) (lf 1144037459983581280) (lf 936856486981271620) (lf 125355869642884)) (node (lf 58829979623499) (lf 900814489246040108) (lf 58829979623499) (lf 58829979623499)) (node (lf 876647) (lf 112157300277324) (lf 876647) (lf 876647))) (node (node (lf 106507) (lf 11543863340) (lf 114358336749576) (lf 106507)) (node (lf 12819243183) (lf 10469687324) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 1144026463994478644) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114800375) (lf 9371981937213971415130) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 105557411659787) (lf 936849886958714892) (lf 1812127763)) (node (lf 12685107373) (lf 139649520484396) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 5772050486) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 1130496974353940492) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 1144019866924613643) (lf 107763145932836) (lf 8043492070650799079562)) (node (lf 112713432342723) (lf 139651667968076) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307766132901) (lf 9150503900445091135552) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 16845717546) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3441021) (lf 138003608961118) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 94568200896536) (lf 8560226106682844512324) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 981879282807259180) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047094321) (lf 123151745466452) (lf 7047094321) (lf 7047094321))) (node (node (lf 112710479126669) (lf 1106004) (lf 936849886690279432) (lf 112710479126669)) (node (lf 105564995960976) (lf 85767678771228) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107586579) (lf 1008926169741606964) (lf 6107586579) (lf 6107586579)) (node (lf 2056315) (lf 1117019159479009382) (lf 2056315) (lf 2056315))) (node (node (lf 46732801187861) (lf 9329000500) (lf 12349243412) (lf 46732801187861)) (node (lf 140200686117051) (lf 12885426230) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701911) (lf 1117012562409111606) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 1130496974890811412) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873428) (lf 112157300195339) (lf 13289062470) (lf 990895282651873428)) (node (lf 98531217821732469624815622) (lf 123159932829786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 9150566950839874437184) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 1130496975964553252) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 83571944095768) (lf 1130525565549002822) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 83568655499288) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724033677) (lf 1035922479409578028) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 125351439925332) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 16643981323) (lf 6272586616372495335436) (lf 1187979)) (node (lf 34638307581975) (lf 1035913683047972892) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167561) (lf 864793387331960886) (lf 5839167561) (lf 5839167561)) (node (lf 2105565) (lf 1103463281693196296) (lf 2105565) (lf 2105565))) (node (node (lf 711652314142883974) (lf 123154362794038) (lf 127553416003606) (lf 711652314142883974)) (node (lf 106115691389105) (lf 125356808634426) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 8265006138411358617658) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 1130493676490096662) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 136348770959444) (lf 828759099465662500) (lf 14966841503)) (node (lf 57729796874311) (lf 136354877866086) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 981894675970031688) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244369) (lf 1130500274633703462) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 85767544340491) (lf 6493884492663606050824) (lf 1368199)) (node (lf 8707709976289488486540) (lf 83569997938712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1026926274868150324) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 1117015860944044118) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 94567328809004) (lf 127552744914956) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 1144000075715657756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510157849) (lf 105560230330422) (lf 6510157849) (lf 6510157849)) (node (lf 141304358756543) (lf 1103489669972656136) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 828746454143238280) (lf 102263910219834) (lf 6494001596149522546714) (lf 828746454143238280)) (node (lf 13624713411) (lf 13422461000) (lf 13624713411) (lf 13624713411)) (node (lf 7181459491) (lf 1116994970223034426) (lf 7181459491) (lf 7181459491)) (node (lf 3309867) (lf 1130496975293464602) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 119853881704459) (lf 7453340383171314171946) (lf 12013887651)) (node (lf 110514274869385) (lf 94563637575724) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288167125515646877738) (lf 9371954905720602493000) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539297) (lf 1130507971483648042) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 936845487368699952) (lf 548883)) (node (lf 10847144907794593103878) (lf 1144040758250029158) (lf 999907981276201030) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 8265060173910305767468) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1040431) (lf 9371927886321861476428) (lf 1040431) (lf 1040431))) (node (node (lf 1155211) (lf 1105974) (lf 7305649318299359805448) (lf 1155211)) (node (lf 855780697969082534) (lf 126454307012636) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 123709085556881) (lf 125351037141044) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 1026943867457142880) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 112159514787892) (lf 8191246158425383026700) (lf 14161191059)) (node (lf 12684992669) (lf 13422362676) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 7114227766) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 1103490769752735756) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 109960223342664) (lf 12349390886) (lf 1286173)) (node (lf 112713432342661) (lf 15301640276) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003056068993060733092) (lf 1026926274868314176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506491) (lf 2056376) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1130514569895690302) (lf 1597587)) (node (lf 102816082649251) (lf 10201235480) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386436) (lf 1144008871808516140) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007735) (lf 139646433149012) (lf 1007735) (lf 1007735))) (node (node (lf 112711552966797) (lf 14630838362) (lf 7305793433487435923464) (lf 112711552966797)) (node (lf 3959857203) (lf 8043618171436002656284) (lf 3959857203) (lf 3959857203)) (node (lf 5704933397) (lf 1117012562409111604) (lf 5704933397) (lf 5704933397)) (node (lf 1007675) (lf 137998105485324) (lf 1007675) (lf 1007675))) (node (node (lf 702645114753925252) (lf 139647305891892) (lf 111060607123476) (lf 702645114753925252)) (node (lf 140200551866527) (lf 704566) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 123152416636982) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 138001058529300) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 9060401236) (lf 122058542137406) (lf 1302559)) (node (lf 127007486189767) (lf 136354072559706) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108013067185963206) (lf 9150593972437638709312) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3227975) (lf 1103486373316771876) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 981868290979348504) (lf 1103496271471706186) (lf 10000375941)) (node (lf 97318390292621) (lf 864774695634255896) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 102258474139700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 1144040757645852756) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 17046790270) (lf 7453178237092054122508) (lf 1695889)) (node (lf 11437512780695877238806) (lf 981870486714236956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967255) (lf 981886979388424246) (lf 8120967255) (lf 8120967255)) (node (lf 2007229) (lf 1130488177992351752) (lf 2007229) (lf 2007229))) (node (node (lf 86871553228934) (lf 7113981963) (lf 7305766419586253045782) (lf 86871553228934)) (node (lf 9445602264933595545776) (lf 139650460008506) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 8043699252721969889338) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 1130500273559961622) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 123154362794070) (lf 7305793448880598712356) (lf 2885984291)) (node (lf 57729259986953) (lf 139654620758136) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1117002666804412488) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 1130511269750145062) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 981870486713761803) (lf 7305577260705321746440) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 1026904284635775000) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 109956800512052) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 126450951569494) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 981879282806915083) (lf 7010510422517748121612) (lf 5435957257)) (node (lf 105016045559987) (lf 102266124582956) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909905947) (lf 109956800512054) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099733975230) (lf 1130514566271811592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50029725442067) (lf 102261695397899) (lf 7453250302382673575962) (lf 50029725442067)) (node (lf 14161600707) (lf 126457259802696) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 981886980462428218) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 1130511268944838682) (lf 3522861) (lf 3522861))) (node (node (lf 29140078338083) (lf 1144034161448697946) (lf 891813893100847152) (lf 29140078338083)) (node (lf 128107132035269) (lf 1116987273641377836) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 9150620998433449492552) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 1130512369530224682) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1130525564072607792) (lf 1138821)) (node (lf 1035923583015338118) (lf 139646433312779) (lf 1044949475108126800) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 9371864818334892130348) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584173789402480686) (lf 9150611993433217990732) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 1155085) (lf 12886007872) (lf 828759097586614280) (lf 1155085)) (node (lf 4362477585) (lf 774704903452196892) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322190992) (lf 139646433132596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956299961) (lf 9371981940512506298464) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013756563) (lf 5771788299) (lf 82473304375316) (lf 12013756563)) (node (lf 69823350956091) (lf 14630469684) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 125351037157430) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 936825696562053132) (lf 3449251) (lf 3449251))) (node (node (lf 156132597465100) (lf 112155823800331) (lf 127554758180906) (lf 156132597465100)) (node (lf 918844288368394372) (lf 17046683732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274595) (lf 981890277923536960) (lf 7047274595) (lf 7047274595)) (node (lf 3375425) (lf 16443293766) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 702645114081869848) (lf 1130531062570352702) (lf 872488965)) (node (lf 837764100167843978) (lf 126454038577176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 9150566939844758159404) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 1117012562409111636) (lf 1007715) (lf 1007715))) (node (node (lf 7527046286980976582794) (lf 15301927012) (lf 7674737322161552801800) (lf 7527046286980976582794)) (node (lf 102266595197074) (lf 864776897476165660) (lf 102266595197074) (lf 102266595197074)) (node (lf 6376054855) (lf 1117015860944044084) (lf 6376054855) (lf 6376054855)) (node (lf 1007725) (lf 137999850315814) (lf 1007725) (lf 1007725))) (node (node (lf 85771907383428) (lf 5637586955) (lf 7453277320681902964756) (lf 85771907383428)) (node (lf 9371810785588751483038) (lf 15435874358) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612367) (lf 126450951569462) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277077) (lf 1103496267847827476) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 123151745449991) (lf 122058944790596) (lf 4228112407)) (node (lf 1035941177416278150) (lf 15033253984) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108013067185733798) (lf 9371972915721065496640) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3195211) (lf 1103492970386636836) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 1130531063375659082) (lf 13221666949)) (node (lf 97318390243469) (lf 9371783742546483036184) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 119852807667764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1008926169741606998) (lf 2056419) (lf 2056419))) (node (node (lf 1302663) (lf 837764097751072812) (lf 91268860657676) (lf 1302663)) (node (lf 136352328261784) (lf 1116978477548617756) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120885273) (lf 102261695397942) (lf 8120885273) (lf 8120885273)) (node (lf 9445858999802391134396) (lf 1130493675550572552) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1677910025) (lf 139646432886795) (lf 90170288537626) (lf 1677910025)) (node (lf 1597507) (lf 119859653066816) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 102260353433658) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227941) (lf 1130514567211335702) (lf 3227941) (lf 3227941))) (node (node (lf 6644129827) (lf 9329000534) (lf 7305766428382346068006) (lf 6644129827)) (node (lf 7047028805) (lf 94563771777068) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 109958277021768) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473755) (lf 1103496269055787046) (lf 3473755) (lf 3473755)))) (node (node (node (lf 110511187370117) (lf 1035913685531148316) (lf 7305586267904576503816) (lf 110511187370117)) (node (lf 3154468903) (lf 9150593950447406153752) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 109958276907060) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 1144050653250650198) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 1035922481624170540) (lf 7010528436916257636364) (lf 14026940557)) (node (lf 105015911211163) (lf 11543412780) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 112155823800374) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249067233) (lf 1130525561388253192) (lf 17249067233) (lf 17249067233))) (node (node (lf 85232590957989897410068490) (lf 918839882200645643) (lf 936849887898239002) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 13690896460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 9371981919621785370682) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 1130514567479771162) (lf 3309873) (lf 3309873))) (node (node (lf 10773132750418740527108) (lf 123152416636939) (lf 7305793455477668479024) (lf 10773132750418740527108)) (node (lf 1044949476249747652) (lf 7379562415175108132908) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 892973) (lf 112155958083660) (lf 892973) (lf 892973)) (node (lf 3441003) (lf 1130525563669954602) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 138001998348358) (lf 1138823)) (node (lf 1400875) (lf 702645110390882328) (lf 8560226103384309628990) (lf 1400875)) (node (lf 981897982156300426) (lf 1035922479140995116) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 860209) (lf 1117004865827848268) (lf 860209) (lf 860209))) (node (node (lf 81000834017446539126980612) (lf 13422911560) (lf 8560081958509419560968) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 85767544537116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 126450683002932) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 9150621013826612281444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801122323) (lf 123154362794036) (lf 6125012668180596998164) (lf 46732801122323)) (node (lf 96114251527134608856825886) (lf 868404) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832738461) (lf 1008926169741606966) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 16442884116) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 981896878281670732) (lf 114361021104176) (lf 121506572230797)) (node (lf 1026932878649892996) (lf 15435874390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6913024071) (lf 1116998268757917760) (lf 6913024071) (lf 6913024071)) (node (lf 3506497) (lf 16846028880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 83572212269080) (lf 1103509465208782916) (lf 2483134469)) (node (lf 26941055131661) (lf 7379472332187444281368) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 9150593961442522431532) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 123152416637012) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 15436177510) (lf 8560226073697495678984) (lf 385055)) (node (lf 1387172460461703188) (lf 9150503880653881835548) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232641470535) (lf 1144039658134208564) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056413) (lf 138001997799494) (lf 2056413) (lf 2056413))) (node (node (lf 84022336846697872777953286) (lf 9328836662) (lf 8560226080294565445652) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 105565599039546) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621479582) (lf 1144050653250650166) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293463) (lf 1130531059751780372) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 126453166162004) (lf 127557308317776) (lf 12819095707)) (node (lf 4899528773) (lf 15301689444) (lf 4899528773) (lf 4899528773)) (node (lf 8121032807) (lf 9372062987713613070400) (lf 8121032807) (lf 8121032807)) (node (lf 3490125) (lf 1130525563267301412) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 85771235524636) (lf 5534653800828964536328) (lf 319495)) (node (lf 130303739076749) (lf 8265042148516679974936) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 900825483422728244) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1117012562409111638) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 918828887084204043) (lf 107761535320076) (lf 1695903)) (node (lf 34638576115755) (lf 9150593952646429409308) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120868937) (lf 105558888153142) (lf 8120868937) (lf 8120868937)) (node (lf 8523604031) (lf 792708309462679560) (lf 8523604031) (lf 8523604031))) (node (node (lf 101715094446217) (lf 918836583665713163) (lf 107762474844186) (lf 101715094446217)) (node (lf 6644359235) (lf 12885770304) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 1116994970223018042) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 16845586458) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1008926169741606923) (lf 7453277332776530870314) (lf 15235063971)) (node (lf 5436416009) (lf 1116987273641361452) (lf 5436416009) (lf 5436416009)) (node (lf 7315742763) (lf 9371927884122838220872) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 1130531060959739942) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 1144000075715018763) (lf 96766150443016) (lf 900799099506311300)) (node (lf 385063) (lf 105563585773596) (lf 385063) (lf 385063)) (node (lf 6510223437) (lf 1008918473160097844) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 9371954915616207143002) (lf 8523800631) (lf 8523800631))) (node (node (lf 936845489248239752) (lf 1144008871808172043) (lf 7305703363693911605260) (lf 936845489248239752)) (node (lf 9224227824150619963546) (lf 125355869110316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350219) (lf 1035940071326974006) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248821441) (lf 1130488178260787212) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 981890277923356683) (lf 8191246166121964421146) (lf 120407060603027)) (node (lf 55531042054213) (lf 125358016593996) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 900825484228100160) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473717) (lf 1130531060154433562) (lf 3473717) (lf 3473717))) (node (node (lf 94569074278532) (lf 1117015860944044043) (lf 891817192172601406) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 864785693569187884) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676941) (lf 1117004865827668044) (lf 15906676941) (lf 15906676941)) (node (lf 3309935) (lf 101166881923120) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 1130512369932877872) (lf 548869)) (node (lf 1368103) (lf 125351439925259) (lf 999906881764573252) (lf 1368103)) (node (lf 58829979639883) (lf 900814490588217388) (lf 58829979639883) (lf 58829979639883)) (node (lf 1040491) (lf 1117004865827684428) (lf 1040491) (lf 1040491))) (node (node (lf 221195) (lf 1105972) (lf 127552476479496) (lf 221195)) (node (lf 11745452199) (lf 119857237147676) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573321) (lf 5772050484) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 1117012562409242714) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 105562444922932) (lf 7305766414088694906892) (lf 10134659219)) (node (lf 12685107357) (lf 442420) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 119852807913526) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 1103478675124649996) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 109960223162440) (lf 108862657576996) (lf 8043618172539944263818)) (node (lf 125907571876035) (lf 704596) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 9371864829330008408128) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 16443113520) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3473789) (lf 134705745166440) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 10200973336) (lf 8191291226307494019142) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1008900880974135340) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657384043480219696) (lf 125351037157460) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 95118293049477) (lf 688139) (lf 999900281473581064) (lf 95118293049477)) (node (lf 105564995944592) (lf 1035913683047727132) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 1026940568519524404) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 1144040757645885542) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122309) (lf 136348502523956) (lf 104463537258516) (lf 46732801122309)) (node (lf 140200686117039) (lf 13422362678) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451415) (lf 1144034160575987766) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 1103478675661520916) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873420) (lf 112159515033676) (lf 13960151120) (lf 990895282651873420)) (node (lf 98531217821735768226848774) (lf 125358956118106) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 9371927879724791709760) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342661) (lf 1103478676735262756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 83572212531224) (lf 1103509465343000646) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 1026904284635496472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 1116987273641803820) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1117018059967332436) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 16644137080) (lf 828747003226963980) (lf 1187975)) (node (lf 65425170161703) (lf 85769021194268) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120885333) (lf 918836583665713206) (lf 8120885333) (lf 8120885333)) (node (lf 2105533) (lf 1103464381204840456) (lf 2105533) (lf 2105533))) (node (node (lf 711652314142883974) (lf 123151745204235) (lf 7231862349700968775702) (lf 711652314142883974)) (node (lf 141300197744825) (lf 126456320278586) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338129) (lf 864793390150582330) (lf 6510338129) (lf 6510338129)) (node (lf 3375389) (lf 1130494776001740822) (lf 3375389) (lf 3375389))) (node (node (lf 999903581552459926) (lf 139646433132555) (lf 7231916400593078714404) (lf 999903581552459926)) (node (lf 44535120453641) (lf 139653412798566) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 1008916274136907848) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 138001058676774) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 85771235786780) (lf 7305541231908302716936) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1116976278525345816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 647239) (lf 105560230330420) (lf 647239) (lf 647239)) (node (lf 958549) (lf 1144037459110920278) (lf 958549) (lf 958549))) (node (node (lf 3288473613) (lf 94567060389932) (lf 7305649320498383061004) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 9372062967922403770396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120967193) (lf 1116998268757737526) (lf 8120967193) (lf 8120967193)) (node (lf 140204310257855) (lf 1130511267736879112) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101165338640520) (lf 981886979388424203) (lf 7674593216869081333786) (lf 101165338640520)) (node (lf 14161584323) (lf 13422477384) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1144016568389910586) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 1130500273828397082) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 119856096428122) (lf 8191210146121038413866) (lf 15235113123)) (node (lf 128107132035271) (lf 94563771793452) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 8486529204579442917448) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 1103489672254357546) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 1103496269726875696) (lf 548899)) (node (lf 10847144912193109417990) (lf 1144040757645852683) (lf 1044943977549987910) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 8412634126500250615852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523702375) (lf 1008918473831350348) (lf 8523702375) (lf 8523702375))) (node (node (lf 1269899) (lf 1138742) (lf 6272640657369000624136) (lf 1269899)) (node (lf 1450033) (lf 10469851164) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 126450682986548) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147497) (lf 9150612004428334268512) (lf 8121147497) (lf 8121147497))) (node (node (lf 10403111059) (lf 9060384820) (lf 8191264172823892541452) (lf 10403111059)) (node (lf 864795044787617948) (lf 13690830900) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9224362949183415074970) (lf 136347495596086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326211) (lf 1130512367516958732) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 109960491778120) (lf 114360350015526) (lf 15944730714125)) (node (lf 125907571875973) (lf 15435874388) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 105560230494272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 16845881406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1130517868430622782) (lf 1597603)) (node (lf 6862972516324592599178) (lf 10201251864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 8265123224305089069100) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 1008926169741606996) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 14630871130) (lf 7674728314962298044424) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 837755299711893532) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1144034160575987764) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089211) (lf 137999045009434) (lf 2089211) (lf 2089211))) (node (node (lf 702645114753925252) (lf 102258474139659) (lf 114359142055956) (lf 702645114753925252)) (node (lf 864796144299262110) (lf 14630469686) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 1117015860944044086) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 1130507970007253012) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 5772050443) (lf 127556100358206) (lf 2080595991)) (node (lf 927851487757353094) (lf 139652607492186) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108013067185963174) (lf 9371954901322555981888) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3260743) (lf 1103489671851704356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 1008889888743620632) (lf 1130517869235929162) (lf 11074117765)) (node (lf 130304007577771) (lf 83568655515672) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 109955995058228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 136347495776340) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 94567060111404) (lf 8191048000041778364428) (lf 1302667)) (node (lf 136902151184537) (lf 1008892084881113116) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510272537) (lf 1008908577555300406) (lf 6510272537) (lf 6510272537)) (node (lf 1941725) (lf 16442785800) (lf 1941725) (lf 1941725))) (node (node (lf 1253401) (lf 9329000502) (lf 7674701301061115166742) (lf 1253401)) (node (lf 1153027620231151800) (lf 112163071557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095056) (lf 8486421110491804434490) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 1130507970141470742) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 123154631229526) (lf 7674728330355460833316) (lf 2886000675)) (node (lf 5436416069) (lf 900814488306352172) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 1144024264971288648) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359067) (lf 1103490771497566246) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 981870490002604060) (lf 82472499068936) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 83569997955096) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 109956934729780) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 1144040757645852758) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1008900880973791243) (lf 7453232280287582666764) (lf 5436219409)) (node (lf 105016045559979) (lf 105564659515436) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 109956934729782) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118423230) (lf 1103496267042521096) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 50031738724379) (lf 102263910383674) (lf 7674611231267590848538) (lf 50031738724379)) (node (lf 15235342531) (lf 13422641224) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 9371927876426256826426) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1130512368456482842) (lf 3178801) (lf 3178801))) (node (node (lf 29140078338053) (lf 1026943867054456843) (lf 1044936280431722544) (lf 29140078338053)) (node (lf 114912455598217) (lf 1144008871808253996) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 9371981927318366765128) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 1130514568553513002) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1103509463866605616) (lf 1204357)) (node (lf 126455045701766) (lf 139647305891946) (lf 7305793463174249873470) (lf 126455045701766)) (node (lf 120410416439491) (lf 94563772039212) (lf 120410416439491) (lf 120410416439491)) (node (lf 893009) (lf 9371972922318135263308) (lf 893009) (lf 893009))) (node (node (lf 42334217805837) (lf 12885426187) (lf 7231916385199915925512) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 8412490002516081475612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322158224) (lf 119852807929908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905775456441) (lf 1117015860944126048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 9328836660) (lf 6272568606372032331796) (lf 14161240211)) (node (lf 69823350956087) (lf 15033172020) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 7114244150) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 1130517865075179532) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 112159514853452) (lf 12349472816) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 14630469718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1008911876090413120) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 16845946950) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 10201653272) (lf 1103490773510832196) (lf 1409359877)) (node (lf 837765199679471754) (lf 10201415704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323595) (lf 9371927868729675431980) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007699) (lf 1144034160575987796) (lf 1007699) (lf 1007699))) (node (node (lf 7527046286980775231620) (lf 15301959780) (lf 8191246156226359771144) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 9150449837458353291292) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986733143) (lf 1144037459110920244) (lf 7986733143) (lf 7986733143)) (node (lf 208915397509228) (lf 138000118751274) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 85772108734596) (lf 9328820278) (lf 8560081965106489327636) (lf 85772108734596)) (node (lf 1144019871287591070) (lf 868406) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699612319) (lf 1144040757645852726) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 1130517865612050452) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 123154362794068) (lf 127556503011396) (lf 6375596055)) (node (lf 1035941177349128326) (lf 136354475212896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108012517094375590) (lf 1035933474525855808) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375437) (lf 1130514568150859812) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 1130525566220091472) (lf 13221798021)) (node (lf 130304007577765) (lf 9371810764144247308312) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 7113982004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 1026940568519524438) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 837764092583575563) (lf 93467883945996) (lf 1433735)) (node (lf 16644513944) (lf 1144000075715493916) (lf 16644513944) (lf 16644513944)) (node (lf 6510256201) (lf 1116994970222805046) (lf 6510256201) (lf 6510256201)) (node (lf 2089087) (lf 1130494775062216712) (lf 2089087) (lf 2089087))) (node (node (lf 1677893641) (lf 139647305891894) (lf 91269800181786) (lf 1677893641)) (node (lf 4765294659) (lf 123158187999296) (lf 4765294659) (lf 4765294659)) (node (lf 140752589652176) (lf 981886979388637242) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309861) (lf 1130517865746268182) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 139646433148939) (lf 8560145025396877279270) (lf 11208532131)) (node (lf 4899512329) (lf 1008900880973856812) (lf 4899512329) (lf 4899512329)) (node (lf 136355080093896) (lf 1117002666804428872) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490139) (lf 1130517866820010022) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110511187435657) (lf 85769020735499) (lf 8191029983444245594120) (lf 110511187435657)) (node (lf 4228243499) (lf 94568469331996) (lf 4228243499) (lf 4228243499)) (node (lf 999913480378728646) (lf 1144024264971190324) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8121147447) (lf 8412724223781565628506) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 94567060553772) (lf 7305676342096147333132) (lf 11879456905)) (node (lf 102816351084699) (lf 11543429164) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844702937114) (lf 112155958018102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067201) (lf 1103509461182251016) (lf 17249067201) (lf 17249067201))) (node (node (lf 102815008792731) (lf 105558753935371) (lf 999900282681540634) (lf 102815008792731)) (node (lf 1613893) (lf 13690912844) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1116994970223198266) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 1130517866014703642) (lf 3375413) (lf 3375413))) (node (node (lf 10773348923200854310916) (lf 123154631311456) (lf 7674755358550294872112) (lf 10773348923200854310916)) (node (lf 936859236700815496) (lf 864785692092792876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693645) (lf 1008918473160163404) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 1103509463463952426) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 138002266783818) (lf 1204359)) (node (lf 58827831877675) (lf 702645110525100056) (lf 7674737355146901635140) (lf 58827831877675)) (node (lf 981896882577490058) (lf 94565114216492) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 663601) (lf 1144026463994724428) (lf 663601) (lf 663601))) (node (node (lf 81000834017453136398098442) (lf 13691314252) (lf 855785093397463048) (lf 81000834017453136398098442)) (node (lf 105564995961004) (lf 85767678754844) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 7114244148) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 1117018059967381604) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004497941) (lf 123154631229492) (lf 90169885884436) (lf 29139004497941)) (node (lf 96114251522628260181950494) (lf 16643981364) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 1026940568519524406) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 16845537300) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 1008918473160097803) (lf 127555160834096) (lf 103914386137229)) (node (lf 1630279) (lf 868438) (lf 1630279) (lf 1630279)) (node (lf 6913024039) (lf 1144019866924793920) (lf 6913024039) (lf 6913024039)) (node (lf 3522881) (lf 16846143582) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 83572212285464) (lf 1130514570432561222) (lf 4630618117)) (node (lf 24741897609229) (lf 774702704563159064) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 9371954890327439704108) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 1117015860944044116) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 868363) (lf 8560289124092278980616) (lf 647199)) (node (lf 11363716796102272647188) (lf 85767679016988) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65427317907527) (lf 136347495776308) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056381) (lf 138002266234954) (lf 2056381) (lf 2056381))) (node (node (lf 84023517438318590189256710) (lf 119855827861558) (lf 84672461881366) (lf 84023517438318590189256710)) (node (lf 21475369022) (lf 112162668904506) (lf 21475369022) (lf 21475369022)) (node (lf 9371954918371161129118) (lf 864793388674187322) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326231) (lf 1130488178931875862) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 9060565076) (lf 127558247841886) (lf 14966579355)) (node (lf 57729259987013) (lf 136354743648356) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 8486421118188385828936) (lf 7047274569) (lf 7047274569)) (node (lf 3539277) (lf 1103509463061299236) (lf 3539277) (lf 3539277)))) (node (node (node (lf 581639) (lf 85765531074571) (lf 76974940848136) (lf 581639)) (node (lf 6936768500368374268044) (lf 83568655761432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 663631) (lf 105558753935412) (lf 663631) (lf 663631)) (node (lf 1728691) (lf 1144034160575987798) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 94563637493767) (lf 108861046964236) (lf 1695919)) (node (lf 34638576115739) (lf 1035913683316555804) (lf 34638576115739) (lf 34638576115739)) (node (lf 5704851481) (lf 981890277923356726) (lf 5704851481) (lf 5704851481)) (node (lf 14093884496544902398014) (lf 1130500272620437512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828746454143238280) (lf 102260219002891) (lf 108861986488346) (lf 828746454143238280)) (node (lf 5570650179) (lf 136352327729216) (lf 5570650179) (lf 5570650179)) (node (lf 6778806339) (lf 1144016568389894202) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 1130493676758532122) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 1008926172627337306) (lf 855785095679164458) (lf 11476983971)) (node (lf 57729796874249) (lf 1144008871808237612) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181459531) (lf 8486511190180933402696) (lf 7181459531) (lf 7181459531)) (node (lf 3408225) (lf 1103478677137915946) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900803497552822404) (lf 1144000076588236828) (lf 12349145096) (lf 900803497552822404)) (node (lf 516143) (lf 109961632350236) (lf 516143) (lf 516143)) (node (lf 6510223433) (lf 1026932871938015284) (lf 6510223433) (lf 6510223433)) (node (lf 7986798679) (lf 1026940568922259546) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1144008872681259052) (lf 7453277316283856453644) (lf 1204243)) (node (lf 9224218816401005428890) (lf 126455380754476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350171) (lf 112157300195382) (lf 122610379350171) (lf 122610379350171)) (node (lf 1157564758855778496) (lf 16845471756) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120409073885339) (lf 1008911876090232843) (lf 7674755346455666966554) (lf 120409073885339)) (node (lf 55531042086981) (lf 126457528238156) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 900825484362317888) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506485) (lf 16443015204) (lf 3506485) (lf 3506485))) (node (node (lf 125355869642914) (lf 1117015862219309152) (lf 999903583229689918) (lf 125355869642914)) (node (lf 1663051) (lf 9150449846254446313516) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1144026463994544204) (lf 15906676909) (lf 15906676909)) (node (lf 3408241) (lf 1130507971886301232) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286731) (lf 3391859) (lf 909823889604427824) (lf 286731)) (node (lf 56628540203047) (lf 1144039658134208523) (lf 1044942878038360132) (lf 56628540203047)) (node (lf 58829979607107) (lf 9150485875051465343020) (lf 58829979607107) (lf 58829979607107)) (node (lf 876623) (lf 1144026463994560588) (lf 876623) (lf 876623))) (node (node (lf 352267) (lf 425995) (lf 6272631650169745866760) (lf 352267)) (node (lf 12819226795) (lf 123155772080156) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 119852807913524) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 1144034160576118874) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 109960223064116) (lf 7453340366678639755276) (lf 10403094675)) (node (lf 12953559213) (lf 12482723892) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 123151745450038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 1130500272888872972) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 109960223178824) (lf 114360215797796) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 14630469716) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 105558888316992) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 16845766704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1130511271360757822) (lf 1597579)) (node (lf 102816082665643) (lf 105563317338136) (lf 8560226107782356140102) (lf 102816082665643)) (node (lf 42336231399437) (lf 94565114232876) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 7114244180) (lf 958563) (lf 958563))) (node (node (lf 112710479093893) (lf 1138772) (lf 7231979435594699227144) (lf 112710479093893)) (node (lf 1466419) (lf 1116978477548355612) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1035947767908483124) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 9372063008604333998182) (lf 1007723) (lf 1007723))) (node (node (lf 83418980732527781374738436) (lf 139647037456436) (lf 107762072190996) (lf 83418980732527781374738436)) (node (lf 140200686117023) (lf 13690830902) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658223678075989245982) (lf 1026943867054456886) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 1130500273425743892) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 1117004867103031372) (lf 15570763880) (lf 8117414155484147122316)) (node (lf 113812943986883) (lf 126458467762266) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608413863) (lf 8486511185782886891584) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 792723702625468452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 83571944112152) (lf 1130531063107223622) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 83569997676568) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793800333) (lf 1144008871808679980) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 1144039658134208596) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 17046757502) (lf 7010456379322219577356) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1116978477548601372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839167513) (lf 102260219002934) (lf 5839167513) (lf 5839167513)) (node (lf 2007277) (lf 1130485978969063432) (lf 2007277) (lf 2007277))) (node (node (lf 83573018345606) (lf 123154631229494) (lf 7674584207470803320854) (lf 83573018345606)) (node (lf 106115557171377) (lf 12483117114) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818512) (lf 9150449853951027707962) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440925) (lf 1130496975025029142) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 119855827861590) (lf 7305703376888051138596) (lf 1335331)) (node (lf 7047028807) (lf 16643981418) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 1026930672914825288) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 1130507971215212582) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 85767678558219) (lf 81372987424776) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1143997876692221976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 778319) (lf 1116998268757737524) (lf 778319) (lf 778319)) (node (lf 958517) (lf 125351439925334) (lf 958517) (lf 958517))) (node (node (lf 5435957261) (lf 94563771711499) (lf 7453223273088327909388) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 11543150636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120770585) (lf 1144019866924613686) (lf 8120770585) (lf 8120770585)) (node (lf 1153061709118619870) (lf 1103490769484300296) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 101165338624136) (lf 1026922976333217803) (lf 8191102050933888303130) (lf 101165338624136)) (node (lf 15235326147) (lf 123158724870216) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 8265123232001670463546) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 138001058578458) (lf 3440941) (lf 3440941))) (node (node (lf 8338730055520019054755) (lf 1117012563684425818) (lf 855785096081817648) (lf 8338730055520019054755)) (node (lf 114912455614601) (lf 1008900880973873196) (lf 114912455614601) (lf 114912455614601)) (node (lf 893035) (lf 9150611991234194735176) (lf 893035) (lf 893035)) (node (lf 3391845) (lf 1130511270018580522) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 936845487771353136) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1144040758518464614) (lf 936859785516154954) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 918828889097732140) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523702351) (lf 9150593979034708475980) (lf 8523702351) (lf 8523702351))) (node (node (lf 1400971) (lf 12482723851) (lf 828753600028393480) (lf 1400971)) (node (lf 4362477615) (lf 136349911810076) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322191048) (lf 7114227764) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583272) (lf 9371972933313251541088) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 5637570571) (lf 8560199054298754662412) (lf 12013723795)) (node (lf 1564735) (lf 688180) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 139646433132598) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 1130514566540247052) (lf 3350935) (lf 3350935))) (node (node (lf 156132597514252) (lf 1117002667811340360) (lf 12349423658) (lf 156132597514252)) (node (lf 125907840311429) (lf 868436) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 1116998268757901376) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277119) (lf 16443277380) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 1130525565012131902) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 123155503644696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124496039062568972) (lf 8486484153190006341676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 1026940568519524436) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 15033491552) (lf 8191237149027105013768) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 8412580074508629049372) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 1035951066443415604) (lf 5704818709) (lf 5704818709)) (node (lf 2056411) (lf 2056309) (lf 2056411) (lf 2056411))) (node (node (lf 85772108734610) (lf 105557411676171) (lf 122055723565076) (lf 85772108734610)) (node (lf 1144019871287689390) (lf 15033172022) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 140202833862863) (lf 1144037459110920246) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 1130512368053829652) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 9328836692) (lf 108864805060676) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 125359358771296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1044962122311188646) (lf 8486529200181396406336) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3293511) (lf 1103490771363348516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 1116976279532273688) (lf 1130525565817438282) (lf 13221601413)) (node (lf 95119232770189) (lf 1143997876691976216) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 5637586996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 139646433312852) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 94567328546860) (lf 8559982881516640485388) (lf 1433739)) (node (lf 12886417560) (lf 1035913683047989276) (lf 12886417560) (lf 12886417560)) (node (lf 8120885321) (lf 1026922976333217846) (lf 8120885321) (lf 8120885321)) (node (lf 1941693) (lf 16845438984) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 136348502523958) (lf 8191210135125922136086) (lf 13745439023113)) (node (lf 1153027620231151792) (lf 12885590080) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 918836585679126586) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178789) (lf 1103489670912180246) (lf 3178789) (lf 3178789))) (node (node (lf 6644097059) (lf 126450683002891) (lf 7674737337554715590692) (lf 6644097059)) (node (lf 57729796874309) (lf 918828887084269612) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093924) (lf 981894675970048072) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 1130512369261789222) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205143286557491204) (lf 1008892084880637963) (lf 6051207670890045292552) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 1116976278525362200) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 981894675969933364) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 136347495776342) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1008900883859898412) (lf 8191102043237306908684) (lf 9731940489)) (node (lf 105015911276715) (lf 109962706092076) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 109958276907062) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443547838) (lf 1130517864806744072) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 50031738740763) (lf 1144016568389681163) (lf 7010555466210603302938) (lf 50031738740763)) (node (lf 14161633475) (lf 136352864600136) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 9371954898024021098554) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 909811794976522266) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 1035951068658057312) (lf 7453340386469849055280) (lf 55528894341157)) (node (lf 128106595131529) (lf 8043618180232095678508) (lf 128106595131529) (lf 128106595131529)) (node (lf 893029) (lf 1117002666804592712) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 936842189236469802) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 134703329247300) (lf 1335429)) (node (lf 126455515504774) (lf 1144050654123114616) (lf 8191246185913173721150) (lf 126455515504774)) (node (lf 8043708269824413548682) (lf 981879282807242796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892977) (lf 1035940071595622476) (lf 892977) (lf 892977))) (node (node (lf 80999653353768227677749252) (lf 12886040640) (lf 7305703361494888349704) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 774704904928591900) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 123151745466420) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 1144037459111002208) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 119852807651339) (lf 7010438369321756573716) (lf 1220629)) (node (lf 69823216705591) (lf 15301640244) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 136347495612470) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 1103509461450686476) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 112155958018059) (lf 107763951239216) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 15033172054) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 1026926274868330560) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 16845979722) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 10201686040) (lf 1103496271069052996) (lf 2483101701)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 8486511174787770613804) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 1026943867054456916) (lf 1007667) (lf 1007667))) (node (node (lf 253969) (lf 15436144742) (lf 8560181037701221892104) (lf 253969)) (node (lf 1387137825643986964) (lf 900805694495195164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376054807) (lf 125351439925300) (lf 6376054807) (lf 6376054807)) (node (lf 2105595) (lf 16443179131) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 9060401206) (lf 891813891221798932) (lf 1237015)) (node (lf 1144019321196232862) (lf 16643981366) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144037465621479630) (lf 136347495776310) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227927) (lf 1130525562193559572) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 123151745449995) (lf 114362497499206) (lf 6375858207)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1116998268758081600) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 1103496268921569316) (lf 3391821) (lf 3391821)))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 1103509466014089296) (lf 73735)) (node (lf 130304007577741) (lf 900803493995544600) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 136347495350324) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1035947767908483158) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 864785690750451723) (lf 12349177868) (lf 1695879)) (node (lf 136352328261784) (lf 981870487788011548) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120967253) (lf 900825483422728246) (lf 8120967253) (lf 8120967253)) (node (lf 8523800671) (lf 1130496974085505032) (lf 8523800671) (lf 8523800671))) (node (node (lf 101715094462613) (lf 864793387331960843) (lf 93468823470106) (lf 101715094462613)) (node (lf 5033730115) (lf 125357211287616) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1008908577555513402) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 1130525562327777302) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 139647305891926) (lf 8560226090190170095654) (lf 11476967587)) (node (lf 57729259970569) (lf 1026915279751774252) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080077512) (lf 981894677043822664) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539291) (lf 1130525563401519142) (lf 3539291) (lf 3539291)))) (node (node (node (lf 684626317392527492) (lf 85771235967004) (lf 84671522357256) (lf 684626317392527492)) (node (lf 385067) (lf 10469408796) (lf 385067) (lf 385067)) (node (lf 1712209) (lf 112155823800372) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 1008926170412744794) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940553) (lf 94567328989228) (lf 7453250294686092181516) (lf 14026940553)) (node (lf 9224227824150620029098) (lf 119858310889516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 981896874993221686) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249018081) (lf 1130531058946473992) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 105562176667712) (lf 7305766421785276301338) (lf 120407194837147)) (node (lf 46734412161093) (lf 119860458373196) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 1144016568390074426) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 1130525562596212762) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565667) (lf 1117015860944044039) (lf 8191291214212866113584) (lf 125905692565667)) (node (lf 1044945627757707400) (lf 8043645201829859950636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693613) (lf 1035940071327039564) (lf 7315693613) (lf 7315693613)) (node (lf 3539307) (lf 101166881873968) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 134704134553680) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 8412417942723020161048) (lf 8191246189211708604484) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 1116987273641623596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315726385) (lf 9372062994310682837068) (lf 7315726385) (lf 7315726385))) (node (node (lf 95117487743109) (lf 13690830859) (lf 882806691161735176) (lf 95117487743109)) (node (lf 97318457409680) (lf 837755296490635292) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 136347495612468) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521933496) (lf 1144039658134257764) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46731190542357) (lf 125351036878859) (lf 91269397528596) (lf 46731190542357)) (node (lf 106115691405487) (lf 17046683700) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 1035947767908483126) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 1103473178103300116) (lf 3293449) (lf 3293449))) (node (node (lf 846763051944411276) (lf 1008918476045942860) (lf 12752191550) (lf 846763051944411276)) (node (lf 98530627489893313900199942) (lf 16643981398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 8412697187890150195264) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 16443572328) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 837753097467133963) (lf 1103496271203270726) (lf 2483200005)) (node (lf 26941055082509) (lf 9150359763266782461976) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1026915280154820652) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 1144037459110920276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647215) (lf 1138794) (lf 81373255860236) (lf 647215)) (node (lf 1387172460461588500) (lf 981870486714220572) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641372183) (lf 139646433312820) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105589) (lf 138003608412254) (lf 2105589) (lf 2105589))) (node (node (lf 84023517546408279781031942) (lf 119852807667723) (lf 12349259798) (lf 84023517546408279781031942)) (node (lf 175926223028272) (lf 12482936890) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621381278) (lf 864793388808405050) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195163) (lf 16845553686) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 7114227723) (lf 7305676355290286866468) (lf 12819095703)) (node (lf 40136939708425) (lf 139653278580836) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 9150503904843137646664) (lf 8121032805) (lf 8121032805)) (node (lf 3178833) (lf 1130496976098770982) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 864776894657298443) (lf 6051162634893771505672) (lf 1122439)) (node (lf 8707709976289488486564) (lf 1008889885857841176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 105558888153140) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1026943867054456918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574581133446) (lf 94567060373548) (lf 111060070252556) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 9371981903129110954012) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120868889) (lf 1008911876090232886) (lf 8120868889) (lf 8120868889)) (node (lf 141304358953183) (lf 134702523547656) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 84122707067016) (lf 102263910203450) (lf 111061009776666) (lf 84122707067016)) (node (lf 6644392003) (lf 139650862661696) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 981886979388653626) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 1130494776270176282) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1026940568519524363) (lf 909828291207708714) (lf 12013854883)) (node (lf 7047028745) (lf 837764092583657516) (lf 7047028745) (lf 7047028745)) (node (lf 7181459499) (lf 1008916274808094792) (lf 7181459499) (lf 7181459499)) (node (lf 3490145) (lf 1130500274902138922) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900803498022609030) (lf 11543830572) (lf 107761266884616) (lf 900803498022609030)) (node (lf 11879702699) (lf 112160655638556) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 112157300195380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 9371972930014716657754) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 3624304651) (lf 882806691430170636) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 11543593004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1117004865827602486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 1130493675819008012) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 1026926274868150283) (lf 8560226083593100328986) (lf 120409073901723)) (node (lf 97926681079912863791333380) (lf 13691076684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 900825485704495168) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522869) (lf 16845668388) (lf 3522869) (lf 3522869))) (node (node (lf 1026915284114751620) (lf 1144037459715145824) (lf 891820490707484740) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 7527172396562072010796) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 1008918473160179788) (lf 15906480301) (lf 15906480301)) (node (lf 3441009) (lf 1103489672657010736) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p32997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8e11f823b1f454e4e30e8f9aa723056403b471d90161c729c7c6af1dd64a8c774537780b64dda9c6c5e11fa14e2e3888f80827f0164060933f027d4e2635786ad097e15047eb538781da03023c2c82d0f09411e2cb85a3208d4e1635780912546106c786843720814e0e35693819b6a18246dc537f8cce0ae4968868ea6fb08e477f537b8d5a34e49bcc6091a654dde01a8068a6eb3f442d1903ca6e7206c39153718d5e3d7c7b985a325463db2924c63f0d6a492440247178e2e1b729b7c6610e2e4b4a97dc63f25f61f929b6c04d01594dae043805b039a4d4c110875910361d8299ed33d0eb54da602d9352a6cf11cc9a853658e4e206439052f78116010c05647af8d621ab46b986051ae11e9e35e86bb008601140d3470180660014036820b0e32003438087a707411d5e23492f68e1f1184232903c8e171ec4060870f0e6100163ab875f0e021c2c38c87af00094d8e38293618e5603029afc61d1fe14d7606087270e561c0438287190f560016002806ca6b7202c3d5535980b601747e7535784e2187435786ad1faa41049a984650ebe1c2c3d783a106b24c2c8265355838e08d29a9c1cd04154bde04586af25ed4d4635786ad0a814d3e0148234a69b0a1c11a534b8d5e11842329327a0124a8c80252ed811a4bb2388c711264d0006034800102754d260239270a68f025c3b7c2950e46206c3b75345808a01da993d30d25f20a2403186b10d5e1ab419b8211019a036c0e181bb005a075420f8f871f063e5c993823904763bfa388c28900c62004388533ba67603029a1c80b0e6d4d063568b5b0c0a2d7a99fc737267b202c395533b8e5a4ce694a813aa66f0f9c2d553358c3a3bba3b9c70b0ee54cce30e8f74800b00141d053318bc23d4a997c085010e3d8a996c04d03f54bae97587188e231c44995c2892653018c10847438ff21d0a993c6af0bc230c47ad932589da3e72991c28926054c863048bc8968b1ac4356821d169618345a24711805a0a240459321040a1ac435786ad061e0cdc06d81c3083e1af435c825f1f063e5c2f08b350d621abc35686a30bc22bfc5a38ba917920ab433d82c70f061c443c382e509da3eec11c9012a6431ac40ee8234a63f1ac43568343065d4c761438336a6370a0c981531984da016c35886ad0eda0ce4197531785120cda97ed2fd0ead4c562e48200a62720643ab531180be01da986c6bd0d721ac41318267011e0a1c986530f84ce4c360eb8234a61711c42a0530990321e9a983c45b00ba06c406087270e561c0438287bf0f5611fc28f839ea60b1ac43578185811a0612981c6b126031ab419b52ff83764b6239ac13b00d21cd497ec8190e314bee4168804a5f31ac4101c08f04054bde21b841aa507024494152f58e161d7a979c75f01821c2c39752f18d621ab419752ed8d621abc9764203850e08c20fec1fd002e080a977c1cd04114bb608681888edb0a54060876d25d7206439352e98d621ab406980d5066d4b9e35886ad25cb031c0648336a5c7018c144880183aa084203ec05f00f91c5638a8800a5c31ae43298643008e01242c652df80ca0d841d852dd803200b40fd52db8092497a38bc82b0e2e207640e86b4a5b31ac435792d7811a0622198c4730a810cbe19880d9065d4b06960878483c3077c0f0865ea5ab0c2495942b7822e07a415b52d38cde4b12968c80f0eef20843bb471390221c4c3cb833aa59f037429f52c78d6a151c963881ea59b076c01752cb8cf61b72964c7930f0320b43c052c790421f72962c6a50db91de63bc833d0e261e5a961c82b258320b43ba52bf85764a2635a92890ef14af609c82c89013202431f47c790261f1a3e6c7cd105a1d1295dc6ad0d061ba295cc82d0f994ade35882f905f60abc11752b590261de2959c51b2563028c0d252af86121b4a24bc285045d123e24780cb092d4ab633d8315058d4aae00a802b07254aa60ec81d7253d4a9e17c929f011e075c143822ea54b0c8c17c52a3812211bc1b4841e8d431bdc35052a1a53242ec1e390b285fb1ac418182fca53f1ac417e529d8d5a1bd494dc3070da54a661ec83c1216d4a5e03283aca52b1fe439c52938382052a948c0d101ae00ba947c5ef251b198c2bc928b8d6a1fa4944c8131045076e0ec81db0cbd4a1e032846f07594a160488ef3250711c420f52818d0614da93fc0650d321a141da527d821612a293dc51708a149e637c86a0a4ef1a1434f5275805604ca939c51708a949c602f83f100f549be33486a0a4db19a4341869ca4d711b424a52698d5a1ac46bb526780be03d403d526580be0fbc03d526388fe1e9c40c87bea4c3152c2a486d28a7b11b424a80c70a79496e77584ed1de514ee048836324b514de29d80db0a6d49662359258a4bf017c07b83ed00f5497602f846b07ce0eba92dc43308d2105a92cc3e70929495e35a833b103e20843ca52558bfe195432392538a360c2c36952518a361b4a927c6a9080617ac926c4f124971ad43e69249905a2072923c1dd04594916330868f0aea203c3f3c8210fcd490e35485f90482490635a87691006209291fc5170da548f6354840309ed48ee242848d01bd48e6416882aa46f04540c152358be648ce1488624a4631aac156831105c508660ee8285043148be354851f093e13c2916c5f1085548ae14885f3048148a623c847d1c1d) (ReplayFast.packedGroup 6 0x8847f981cd0e763ddc04281ab01b6033402b86af01821ca4395881b10161d843d582250bc2413c951841f20860d4c1b185a3282240e2110c73b1eee02140d580db01b2034c06680570d5e1ac411a802d038e075c20f8fbb209e00dc230875f018216442d187272086206436b4147a86e0d7c0d5805708ce051c110942f010a0304395880b0f560c747c0926901b203343588734a4d3119c0d58057010a1adc35e81bf069e1d7c2d193830db649a47cb84ed1a814e0e2c880db01b2034c06686b120523f8c11a802d076949a604284670d5e1ab46d2938309da4022110c73b04423d6a0a3c467286e1cec0d580db019a015c35781470dba3d7c934932f1ec64ec406085e12546107c39593711eda0d4c1b1880b1ed61eaca0852698e7606ac06d80d901a6033402b86b1046a4fec01681c71df6020c01980c10ebe1c9c2c885a310323db436bc719281d051e233943706be06ac06c80d3019a015c358808501821c9c40c871904423e0ca058235284200a40a68146897712f425d924888171abc3568fe31fda1b6c2768e82863b036c06c80cd00ae1abc35883fd083e00b41a98363046a3f9c7df82c12631088623394370356015c04280c10e5a1fe43c7872b10161eac394881b0f661d841af81bf01b6033435782212546107c1a9836306390d762d19352863b015c7c08f951f220b062d194108443021423381ab0d5e1a8c35686b105823f1c9348eb9205613b42f08d6b04423a1c205840d05c21b5c1ae42c18d5e1a8c35686b10db60b7c6b6831d1aee13b427585df0bb63f4475e82c505824922979c6af0d624bcc7c6543786be06fca19873b01b21abc35880e901c603ac7ad8f8d1f3a3e1c77e8f9b27f61d5c7c192f39f2e0b7c2f084ed1ad51d7e979820a86bf1d7c79f435d8bf20d741af9248a86b118406054338ebe070479f52f18bc208923afcf810ebe4bc2a18c6af08c21194a06475f8ebe50be39d8f5aa5e34bc47c6538384f6015c07480c10e56202c3ad820b0c0616449c152f1a85a3e747c092f10e763d6c04281ab1f160d0c7c380e91f0e119c9cf87051f0550b60e18f8ca81f0ebc1db806c900f2084403863ea7d71ab43588b39279b0c4c590475f858609e409b81ab00ae019c9e693eb0e721fe43ae875e9a831abc35686b1281e0c4418a8d6c99bb1abc35686b119ba369418b8d40a8570d841c9542180ae5082a14c6051a69509e38e8770a84b1aec35786ad0d6e508e2aa8536a4d3036406686b1038e0734934407180ae01c2a10c03700d1507e0438f82a83b09d41358ffca83717847cb541988c2413c95184652085505e2f0904e8e771ceca0b8f80a76b00cc01a8f01276a3c82a0bd41701b6036406980cd0d5e0844016841f1f2d505e9eb8169282b1b742f08f82a82703640698800a8230efc1d054038b22084a9aac33905451d7e06c80cd0d624bbc1048735a6aa3e0a000c05700021f6c3af82090012000c39a473b837a500c7ce400180ae1c7c39d8000a8075044a0186ad0db62ce299ed33d041950460dd8f8ca81f1abc35686b11a4a0c4c665540d9f2e4a8c7ca540b9f064fcc7bf5403a80650269768f3ea80f3d4ca02c5e11e8d500e0dd82c31f1950067fe82c31e954d0e35686b105064eb23a0d3430e814fce0eb93f2a7ff075c13153fd80c2051a3d8c7910f614fee04586b1049608c29fcd36501814fde026824f03ae07ea9facfdf05be3ff29ebc08f27ad0a6e078829aa7e71ac4047824904654e560289394a7e30b7c0b853ef80ae038c04b806b27db1c7439253eb820604ea9f4c49f0a3e13ca9f3c51f1d1d4f2603193c8a7c303649f053c78cc24f1a9f2d2d9020e06a29f1c27f04694f5e35893d68f0f20bc4108786a7c3031c15153df8d761abc35686b70a6e15042428554a7bb0194235836107594f6e0288130a6db022c078825326d94f664088796a7af07741428234a7ab150c29b47638ec6003c3ed8708a7a70a0410853d18d1e1ad44078821103d4bae06092eb00d54f3e00a80430352061a9e6cf3f02a63b3a9e5c6bd0d6e056c1a65345818e034c9a253c9850220029e3c66f0d1d4f1641787cf90421f3a408c81310214b4e7b492ed1e991b763588b470d5a2f2436e831716691b763588b470d5e2ea43568bc90d462e7433c85250dba20bc410878725a51f1641087c4a783199c15582baa4d308d47f14ce386721ac467193c124d14f0e3588d4519c71ab46718311062e36e2671c6ad1a720c4c67153c1862a334a9dfc6790a461b729dec2ab05714eee230902aa77302343588233046200a406c92d8a5db06e497653b5811a1abc35893b4a76f023435786b1006600d47848f2d276b041c0ca8186a7670ab418b82e4a5a70b941558b1a905720b441592d2a7633d8c2f08f72a75f1274924525ba4b63b2a9d6c1bb066d4bde07792f6a757041c97f539583aa07ea99ccf1d1eb6063477e414380c206fc0a14611a672016c396875d01821844107537da72a1ab45814fa39f464df478153a981de01da9d3c0db274b037419b53218386150298cc6af1fda4a8c7f5470580b609c4060872b0e0a1d6c3569353263216445a29320a747168c9d0cbc10c0a2f129cfc08f050e1ac4118823726314e16357841b270a10840198098a73b07342d1820ea737202c3ad53999e8e3c8c76b9397829e04ea9cac60515fd)) (q (ReplayFast.packedGroup 6 0x4a8c32985b508ce06c4042805701821c9c40c8721280612f421d80ab1a92051e30286090f5e05b456e40b9813a3f8c9798fbf04f650ec9ae80910d5e037420d841f08420d4c1b1873b017102769ae809108ce06c404280570d7a1abc35c840701ba09a420d841f084200b400c835306c602749eb828128763f9c7ef873b00720efc07481470182024c393826310321c843d0809b06fe3e8c2b781fe813b4d7404886af080e037420f802d04d21ac41ad827f0466027407480eb039f40e43ab9010813b08dc32586af26ba4a8c32985b50122107c1b1841b09d6119c0d886ad0d621b6c6a484770eae35cc042805701821c9c40c872101221abc20d84210d4605b416e809d270a3c047558f070b46073a6a4c6bb0d5a1ae43588455015650b429dc6ad1a910d6e9ae80910d5e101c06e841f06a6106c210826928761cec1ad80e3028d101e9ae809108ce06c404280570d5e50bc9f8806327ae50ec13e80c11f7614ec2348fe7080e107a7ddd3d704fa024427586af1fe24d540658fbaa6ab4f5c7f88467010a06c402b827d01821cb43fc878f0db650dca18831b84fa4d5418d5437a7ae3fc423380850362015c13e80c10e5e1f6c3fd872b10161eac36d8eb50d460b7416285910c2550c630e8fde8c27018c10b42c58c26179c162542f812202cc35880e101d2038c0758147046a007c06f846920224fec78a53f1861e088432586af26ba4a8c32985b50122119c0d880850d5a1ac436d835b046208d4016841f083a11a49f8942d82da35ce6bb86031ae5500e019809aa7e3108411b805701821c9c40c87210c96194c2da86ad013a12f40558d4995c6180c56f44bd9e2a3c0478683c50b4635221adc6db08ce02140d8830f0442015c060872b10161eac39388190e42192c357935d2546194c2da809109d61a8c35686b128763ad47df85a31d4a35cc0b682dd0bce0b147f8814708d200cca198098858b015c1e29307074a0d6c25e41cf81821cac405875b0ebe08340e782c50c2e49229ddc0cb05454d8e329864b0d5a1ac42da93751ae54d762768f96a65b1874804530388b2015c1ac9302a60f015c981c3c507414bce05993029f97015c23193631f9540e607480e31e0d3f2e02b87ab0eb60e841df93531f9502e627681b1010a015c0a393191fce038c019846301713eee20d841f08420d4c39d40b9877e02e40604f7f877e35227a6c33720553c26035814d02892fc602b81c7001a07341d094031fa11d8e01080de8e77021407583c5260d02e6395871d00d902ce39d80b301c603ac05c8efb1eea1d5c9ae46d78d5e1ab47f18f471fe612fc36d8e5c8c1f1ab43589038881b40bc8168f0909da1b5a0a3cff31e063fc427687571fd902e605980e91f0e50dc05980e31dfa03ac7cd87571f2e051c9eb8f830bc21abc3588f8d01720b7c1ab8d6b1f220ffc2218d4e817302cc0718efd01d63e6c3ab8f97028e4f5c7c185e101d23e1c05c873b265e3e3497982df1f3a070479f8103081a3dfc0ea82532659103602b803703961d8c11240b38e761abc7dd80b31eda4a8c9ae40b397e2070c0598fbb0d5e1ab4358942f081a3e5495193bb05be35b43078d6a881b50bc0a38fbb17e2070c9f881c101661cec9eb932f0356015c35780c10e52206c39f87610f663e54951840d020605cc16f8f8c881b3d347a9800b0819505e98f8fe097e3051c5f88fbb01664f5ca1b8f831f1a1abc35686b105be3e546b68d6b25461b6ca0b47318e620302a06cf5709da3d4a059c147281a070c9f8943101654fc613b93d704fa3f8a059c0b3281a07040e18fbb0e76051c9eb932f0356015c35780c10e52206c39f876127e24a8ca17942d02e200240819331044950b6a06942f05be50b29f8cf511fd640a408193f0816750c4a0681c3028e4f5c059827d287102cea06816d03163eec39d814727ae4cbc0d580c7019a015c35780c10e52206c39f87610f6650bc7ca92a3285a3e5c00585e10812088c2108095046e02cc77e540d9f3a3eec35784ed281950f63579029205e4a8c276902aa8774c642768ff2a87309dc7f14fbb9f762fc4a1bd31f1f153eee7dd8f8ca867108420d542f828e50669eb8f82a8270f140a7806aa823108423f540f829e04f27ddc14727ae3eec7c144bd897a49227ddcfbb26ba1cec0a393d7265e11940d5805704fa0304394881b0ec20b7ca08821f046e503aa08c14701b2034c0e38210a81f2fc4a05c0c701b20a7a9c1c591042d4d760a393d70e7649a69d886dc881b17842064fbb81b60334357841f005a3eea203c72b10161eac1a9802d00ae0efca0183a0801709d416f800b001a05cc203822497e32fc47c35039897e1b6c6b24d4980ae4d725f8c1470e223e345f8814727ae1c441af873b265e06ac02b86bd0d5a1adc358943101821cac7ad8f83069e202c16f8d491a8a1eac2f0903897e3015c39d81470e224f5c1af8f8d265e06ac6718f830bc250c4060872b10161eac81c8bf11eb540e6a1880db019a015c357860d1f2e4a8c20f8f9506a60d8c1d083bf1f212fc616f814727ae1af435686b90d62504c7bf825f04722fc27ddc14701b2034c10847358e4e030236bc75720550d7ea0e826f1fc50c769978f63039a1d7a0a3c35f037e051c110c27b04fa3f1a0a3d43706be06fca19873b0d5e051c7eb902f1eee08847f982df2832) (ReplayFast.packedGroup 6 0x115c78180b91e01168604e847108ae3fb47e880b984f602e204cc033084a0264391881b0f8216820e9c09d0166074c9b38f948f670b0c39dc5e119a50ffe23684732081074e0e980e301d63bf404580e91f0e102416f80e101660ffc3a7873b0eae3e6a3a7c0630502037a1ffc09d08e20ffa39dc39d0ca6192c35885b51f2e3e042f082c483ff41342f081fe88133e0c1608efc87ff074c07580e301d20274236904d20223c541608ff1044b0b7c2f086b1168d002e39f87610f66002a0ffc39d0ca6192c35883ff1fa9074e357809d0d5a02cc985809d01661abc35681d308ae15020e9c1ff04ea06bc04e80850166015c35786ad01821ca440d873f0ec21ecc0e9800b0e9d087e0d780850e75074e04e80b30d5e1ab42a081ff04ea02140d7805701821ca440d873f0ec21ecc00587fb00c61cac40587ab05be027406e846d209a0f145f8821f046e4cb40e8c0cb01ba0a7a005c2df04ea06bc04286a30d5a1ac4277800b0bc21024112896d044635dc21085f90012072c0e981d1046e1b640b8818b012a49247558eb1009a02d23fdc39d03fe09d404281af00ae0304394881b0f661d8439f82df0ca6192c2da87fb1a934dd43d747fb8c960e7432985b505be09d40d780850d461ac4277800b0bc210241128d71044617e40e681d303a2167c75992488b431abc35683c527aa11fa0ffc09d03fe1abc35680b3261507fe04e80b30ff609f40d7809d010a02cc02b86af0d5a0304395880b0f5607fc9eb8fed1ae64f5c6a4846d0b423aeea188ff09a9302cc9a845a185024f5c031846d1fe24e0c98141ff813a02cc35786ad1a9216840ff874f866240f20ffc09d035e02143a784ef03fd1d3e05986af0d5a0cc47e741ff84fa015c06080b30d5e1ab47bf808f01661abc35686b1046208d411b81c703ae0cc4395880b0eb61c9c40c874f04fa015c3518ebb1f6200dc0fa81f3041608242f782a903fd1686047827d010a06bc02b80c10e56202c3ad872710321c6405986b1073a05ac7e89375041608340e38003058608d40348f5301aa16820b5c08500ae030405986af0d5a0d640b58eff1eff03742a04eff811e1ca440d87030e4e206438c808500ae1ac411a80170052071c0eb8fa1006e003c0348101029a04c4790416b811e015c05986af0d5a1ac42d1854101ba08d40e3875e8173023c04280570182027405986b104fe4fcc1608231046a08dc0e380b926ce40f4394881b0e061c9c40c8721010a015c7d88f0d006e05aa05cc08500ae0304394881b0e061c9c40c87211dfe00dc3978fd11e020d6405c472f80ae1cba77fc72910361c0c39388190e42021402b8fb51dfe0d6401980b98172025a6a4c27d010a06bc02b80c10e56202c3d580b30d5e1ab47f68fbf1a9235ce1988fea9a9302cc35786ad0b464c0c7f88add88da15023fdd3670e1d1d8e13782791f851cee08182c3027d1cbe2d1875e8b4305340a4409d813a3e722cec5951ae110367eb86530c961ac482183ff8b6a0b162d18d70858309fc9fd41ff8b42167492441cf8d0249220b5d403012e0ffc05cc16b001d0276059935d013a073c0ff80b901c603ac206828906ba1c4205cc09d26ba073c0ff82770122119c0d8808500ae1abc060872710321c8405c87111ffa187481682c1081902e62338085036202749ae81cf03fe09dc02b80c10e56202c3d5872710321efc0598281080e0b1439786af25461ab435880b91aee3e54275c60306b70f1404880570d5e0d6a162c0b30502101c04281b104ee13ac17082c50e5f40b498f9020858b1abc9518f9500ae030439388190f7e1cac40587ab05021cec162859f0b36185635186ad0c06185492486651c9d0b1602b80c10e4e20643df872b10161eac39d872f0fb61fec3518eaf05891cee05980b906b907fe16f86db03fd0d6e98383a506a6147ca08841c858308ec23494332805073e04e935d06b61cec16080e901c603ac2068283039d0b069ae809d06b61cec04886af01ba107c1b1835304d24a8c23381b1010a015c060872b10161eac160828315ba3f2c2d1938a8583015ca1e8fc70582409a39dc6af25460b7c32586530b6a1ab4358873a86b74d74059835b01d203ac0e7835d880e3e6a1adc09d0ec61abc9ae92a308ce06c4042835b15ba119c04281b104ee015c060872b10161d6c1ae938b1f8d2b768148fcf0e0a40121adc467010a06c404e876304ee015c060872b10161eac39388190f7e192c357935d2546194c2da80b30d5a1ac42038add017235cc04281b104ee015c06084eb05c235241ad40b98d5e4a8c05986ad0d6202e475cd02906660d0c80d4d499a923e521adc0b30d5a1ac47e3835b0665352639787db0ff61cac40587ab04ee02cc35186ad0d62168c16283371d71101e04886af080d2b7605986ad0d620cdc81647638c961abc9ae92a30ca616d404e86ad0d620b7c39dc6db1ae512f61b180f108a9101e23480f90ec6107a05cc057078a02e20ffc6ad0d622d2a05cc0910d5e1494290839f08fe0d4c210841c813b02cc35686b1013a02e49eb93171fc502e604e935d0122119c0d880850d5e02e40ff80dd04d20a1c13f841f287a3f1c7fe83630b4603a47bf902683ff02e49ae80b30d5a1ac4a1781ff044209c413d83331f860d6e1a18fc483ff1abc04886b1046a00b420e8421083e11a411882370c96))) (q (q (ReplayFast.packedGroup 6 0xc6c2f09375209e3d4c36d870089d7192c329839d0b6a026405986ad1eea3d7c7bb84bb01f21b6c2d1808f04fe282c06f409d873a1c3c04c8d5f044205bc36e80b300ae1abc35880eb0e16023497681890c2203f4083827f063613ac04380c10e56202c3d5809d097e4cc2385c0eb073a1c3c04c8f5f1ee6168c38546118d7a1aec35786b11d6512ee04c926882df05bc30880dd01ae4f5c25d840781321b740598f75080e4ec2308c09902de1cbc6af80dd01a21b7405986af0d620884308878f25da062401480fd020e08d43fd85e10f7e4a8c20390408f7f1b5c77f846b20791e3e7ba846b1ed91cbe06e80d101321b7405986af0d6211b42388f75209a06242f08029046a3fc2308c64b0ca60e742da816f01ba026405986ad0c22101c7ba8fd520aa168c97686db1eaa1c0625f8e6c8c2302646af822101ba034436e80b30d5e1ac430892ed031200a411a941b0637192c329839d0b6a3fcc204831a8c23115c06e80d101321b743588f5f1ee64ec404482c1046a3bec0e380e30e5d05be06b80d1013202cc35786b102de1e3c6af870104fa3ae43084701813205bc3c78d5f04421c023c7c0dd01a2026436e80b326ce11c46b985e120791c06075845701ba034405980570d5e1ac430892ed031200a407e8107046a1b5c1fe92a326323f3c7a88f2f010e0b0c0a7933a8daf115c04c86dd00ae1b5c04380c10e56202c39b85e11fa23d4c2ed8f308daf115c06e80d100ae019c6b68fbf1e8e022416180c1267e4e62308c0eb08ae037406880990dba015c35786b11eda4a8c9d88f7327e60b0411880891eba3bec11b80c1006e10949b2809a82df05bc1ad80d709771abc35880d101663ae21adc6b101ba034435780b3031200a411a810701fa4bb404c86dd06b611c425d85df8366501a25dc27d01321b7425d84090b464e322edc2c3272d12ee1ce864b0ca616d4075845701ba034402b86ad0e163f446b68f531e62073404384ba86b74bb4325839d0ca616d435880dd01a21abc0598189005208d413e810701fa00ac1e280eb08ee115c04c86dd00ae357c23a841d084213ac1ad86d7010e030439388190f7e11fc30186af0d5a3a0c2918e5689d702646af839d0c96194c2da827d00ae1ab47f98fd71eae3cdc04385a3039a12ee161814f0c2234d21adc27d01d6026436e805706b6102404380c10e4e1cac40c880b0f7e1eac27544098b463efa1adc39d0c96194c2da827d01d6015c18d808706b50c6e3568fbf1e8e0b6e36d82c31a6905be07584570196037404c86dd00ae1a8c756827d02de4f5c9978f632762177c2ed84711abe3ddc06086db0e4e1cac396881910161fe43df87ab0f1e1f64275831b08120b6c25d416f813209f41e2839d01d6115c36e86af0ca6192c35685b51ebe168c38093b108e23ddc78a816e8e03026402b82c10e023bea78ac0991ebe168c1ce864b0ca616d413e80eb08ee115c02b86ad1abe11d47bb86db141a0d6e06087270e56206440587bf0f560d6a780c4bf281d3ace0469305031200740838eb301bd3bfe0758f9a9d7712fca078f349d73062401493d29d6703c40d44eb1a6121c62755c09901661abc3588f691fc6359e0468d669ae7026405986af0d623db46b38fea9adb026405986af0d623dcc7f68d67a69e06226afc1b3036e3d5c9768f768e17015c044870b260535463cf879d068133766a08cdc8133026435786ad175a18145d44d4f8d7a1adc6a0834f19b935360d78f8c9a931abc9934cd38db6168c7414bf1a02612fc7a547238d5e1ab435887228ff73fc42358fea8f8317742ec92488f531abc35686b11ada359c2918d5e8e470b7c36d8d6c8e234cf4060461581664c6a2d0c08f04fe037a2cfc0910835027602b83c50139166e02b80c10e4e206438c806d00061d7a293c6031d05102636d852683a73efc1608f0082df1b6c741409d873a0e7c1d2835306b20b849ba4099816602740e9809901c203a407180eb1f1a3e1c77e828301163e6c236816e87ff030499f813c8133027435786ad016602642a0435d85060d72170c6af0447024420f416fa5d2037a0b5c6ad0d62102204cc09d08e602641ff816b0c3a40120b5c0b30d5a037435881d3013a11cc75c809983a60274239846d0ca6192c3568099205a05ac3888fd50b6a4e8a0b5c0b30d5a037435881d3013a11b404c902d06660d0c810409983a605ac04c87110c3a3ff204cc09d08da05ac04c8277078a11c42398457010a015c329864b0d5a1ac42da82e10bc2088c060816f08131ebc3048d7685c302cc02b900926ea4d5a111c72b10161eac204930282d7074c04e847102d640ac98f901c82d705ac04c82770196037404286ad0d6217846bb82230c1235c2111c59126061ea414f881b046e1d84111416b813a11c406e81d301661ab43588f4d08ae021404c827700ae05bc060872b10161eac17084ef2606166c2cf86090c2902660e9809902d64f5c3888fe282d70274236809908e211cc22b86530c9616d475d816b02de1ebc204c5a30c3a3f0a0b5c40902d64cb2204c27104f63f0a04cc1d301324f5ca0b8fe281330274238847308da194c32585b50132352420480b98d761ae4049842508a21ab43588d4f1aa218346a6409983a6027422b80dd010a02cc35686b102de05b42d0809901720b047f1833306863f8205cc09d08e2) (ReplayFast.packedGroup 6 0x37409f416f813a001c35792a30002026402b86530c963d7c7b68f6504da16d423285a3063a22e49cf409d800202cc35686b1262e000404e87032686101a04ec00101661ab4358809d04d20cda04ec09d0132181c36e409d800204fc143809d010e02247f6409d81321b740038001013a04fc14381cd00ae030439388190e3205bc2f087051fa104fe35880b32602000204ec00701323d947b98f5f08c202647b9808900024e7c25d40078c2a00067c6809d013202cc35786ad027e000403193d7041e001c35792a301220ff404c80b30d6206d46a48f6d031200ac20f84690c3a41020dac6af012202cc02b86b1041a06d49828189080e00ac07e8107083e107422b846908e2084413b941f018109de02b872b10161cdc30e8f551d764152108c18b01321b7435690131e962fc47938fdf20221b6c3078035029e021c1e2821d27de30ac0558f06836b026405980570d5e1ab47b28f3d265e03a423280c10e56202c3d581b505c20d4c1b18f6b077e0e7c25f85411eed083604c80b300ae4bb47b2932f01d21194060872710321c640da82e100560d8c7b58039077e3c220dac0991eca11a499940018d5e04fc04c80b30d5a0004003d30b1abd000604e87630d5e04fc951809107fa026405986b1000e35247b68fcf01d24bb40c481070001001e04e813f0d5e024405986ad0d62001c97681890056107c1ad846908e23d547ea905505861b6c25f8d18800f1d8c1fe809900ae3d947af937108ca03a418e81b505c20d8c7b583bf0b360014003820a836b026423283fd26e23d7c35792a30c96194c2da846908e218447ba8f1513c104fe04c86dd036a4f5c25d92ed0bbe06d49eb84bb0d5e1ac404680b30312041c0158029013a101c976827d027e015c3568211207a3d4c7988fed006a053c043820d0182115c2338541209d083603180570e4e206438c820c842306d49eb84bb0d5e1ac404680b30312041c0158029013a101c976827d027e015c044943501321b749eb940500c6015c39388190e3217847f58f23006a053c106c06b076e084406e83ac836b04fc04c80b30d5e1ab438192ed036a06cc6af83311ea106d604e82210e061abc358808d01660624083840725da12f4110809d0e061c0423093b901121abc358808d0166062408380fd080e4bb402b80c10e4e1cac40c880b0e321cdc0da820d276a3d14790814f00d10836044805701821cac405875b0e4e2064390823701321b743b686031a821d7c106840300060724161809b1e86093c77c41b580ae3d2c79385db1f8504fe04e80990dba04fc9eb84bb25da101c2ef84bb0d5e1ac404680b30312041c976827d073a1c3c02b8277036a3fb47a98f31010e00d40a780c10e4e206438c83c900d506d635780b30d5a150413e80570112030439388190e32026436e92ed0d5e1ac404680b30312041c23685e1036909de25d86af0d6202340598189020e03f4976839d0e1e026436e805704ee0224060872b10161cdca0285e100ae3c8c7808ff284ef015c7f68f531e62413c043814f097e0ffa0e6d0090bc23f7a09fc0990e0604fc6af841b06b61cba09fc09d04421c0c35786b1011a02cc0c4810701fa00a497684070d5a1b5c2a08221013a1c0c04692ed080e1abc35880b3031200a407e81070dae0e74387805706360304395880b0e6e0d7c04e82210e064bb418d86af0d620234059818901fa101c1ce870f039a04fc9dc823704ed0c6e325839d0ca616d40448f53209e4dd425f89ce84ef0e7432586530b6a015c3b685a30f5e0c44388413fa01250047a58bf1011204fa0e6c703011a4bb420386af0d6202cc0c4802901fa041c36b839d0e1e015c13b831b010e07349ba875e8daf1ac406e82350dad1c0e04c8f5a8c23023c04c80570d62037411a81c70ebe082c6af8005078a1cba275caed15d60c4c58140019ea2000479744bd9fa23d4c79880018586053c000441b813202cc35786ad0a82357a203c0e91f0d09de1ac845f01121d8c35786b1011a02cc0c4810701fa4bb402b80c10e4e1ca439588191036202c38c87030e6e1d6c0b7827706bf3d147909389281d09de35786b1011a02cc0c4810701fa4bb402b81cd001e00d478c82c325dd05be35786b1011a02cc0c4810725da3c8c7a3816f1f7d083ea0e835f1fbd06d677f80571e463d1c7f88035282505be0a79376813b026436e80b300ae1abc358809d1ed24b4c0468189276e00ac0838f2d029e05bc04382770bc240ac951841f2052115c23484711dfe40b481783c5036a4baa0b7c09d1d5609fc7f1409d81661aec35786b902de02749eb82810c22101c25d84770122106c20f84bd0e9d02760b7809901661abc358809d041e0244951841f1eda00ac0c4420f813a08840b780b30d5e1ab427586110a8209fc35786b1011a02cc0c4810701fa4bb404c86dd00ae357c38093191fa23d4c79881cd0586053c09d87390ff21d74301820e8e030264a0a44eb81321b7405980571eda3d7c7b984bb011211849f982c126ce3d7477d8d5f0392038c301875e813b05bc05986af0d5a15043258653073a16d4110816f013202cc02b86af0d5a357c04e83fd0122107c015835306c64b647b58f7726e20efc23286db074228343d5880b0e5603040718eff0eae3bea04ec64b0ca60e742da816f01321b7405986ad013a13ac976861104fe)) (q (ReplayFast.packedGroup 6 0x2f62ee85d91986102467340b78d6e1af41a78763035e021400086af0d5a3b747e1934b027e404c05e804301de150402d80011dba017c23684732022401405b83590b461cac40587ab00f60edc1d040bd8d5e1ab47bf800b811e1af435c86b1261e08c2004c6b70d7a02641a78763035e021414581c50356027402f812d011603bc06f845708da11cc9ac935f05be073405e872910361cfc3b092f10012002c0b9412d9f0206ac35786ad15ba026435b86bd069e07147c182df0d72098c09681ab0d5e1ab42a0805b05be1d8c0d7808508ae11cc005881b0e5202dc0e6c1ff208107163b186af0d5a1ac40e68fc31fbe4fd49a589691aee35ac6a286db062a002c809881b0eb24d9c9ce9004836b0f9c03d41ab81324c946a7413f89da3372096c6af0d622fbc11d8efc817b11649c340b99f3602de22c80c101da3e1a04ccf5b1f1a3e5c04c80b701b20334329864b0d6202f411a802d017206d404e40b98d6202dc06c80cd017a08d40148017046208dc35d82c127e6086c325813f013202140d586530d7209e4228841b0b5a107c0968f3f05863f5405c81d2825b1af435d81a5062e14ec0b6933919ba4f2c09640bd816e02f409f8099018e034c0e2942507ce08440e286bd0d761ac40d28f8305be17846718aad1a8a4ce49e59344817b04fc05e41b5883616b492e413f816e070406380d9019a1af435b86b1013a02cc11a821f069a0a8a059cf831f3a13b439140999f1a192c05b86530b6a1ab404c8fd126ea0b149ba864b0ca616d435e86bb0d5e1ab40e0904f0db64d8c74182df02da3fb456f82c10349026609f80b70c96194c2da80c701a61af435d8099036a0b040d2827d000209dc16d8fcf1daa16540598fda85b709dc04e80b3208d09de35786b119a2347c0b68aa4836b192c32985b50d6207140da80b304ee3f3c7df8fdb05be17842ce413f827e3e5a162cf53058650a4699413f8c96194c2da8099027e0b040da8f8104ef0b0c16282df1e8d06d635881b505be1cea0e2c0011dae0b7c13b413f8c96194c2da8f810d721aec228840706360b6a05ec1c5016d026605b80d9019a1af435b86b103820d7c05e8099046a087c1a6932519b9026604c8ff2816f000435d86ad0d721ac405b808f058209fc11a8017003e04fc7b48f731d963d7c77d80f501be0cc41ce936705ba106c205878f1eee11447bd84250db6165c70c4331816e023c358827f046a007c000813f1d9603d406f8f5f1ee63da416086bb0ca6192c35686b90b6a3db42d1835b1e7a0b0c16d8d3508a21b6c2368f76827f3e3404286b1016e023c13f8235003e005c118823705824fcc0d7813f26ce0b7419880f506b6037c205841b06ba414c30c904c86bb1ae435d845106ba107c1618fd50c323f6a20fc2db0c064dea20dc0f5003e005c206c3e900f5102e07a83ab00f50cc600082791dd50b7607c846b01bd09e600084611daa016c13c421f81ea0cc209fc2210d6202dc047827f046a007c16086bb0d5e194c32586b90e1e16d41ad813f0a3a0ffc22882dd1d7a3f447a99375209a3c3c1618d1f1a6633ec073821f093e493a16ec6b90d760b04228864b0ca616d416e8f81080f1ae435d84510d5a0b0c7aa8ef91ea2109405c85a3062e386216ec2c104361ab416d831b03a60b747ea42db8d5e0b6c68f431b8d5a168c8208f0d05bb109467e860d1a010b6e699840319f504fe325835b0ca616d4356813f1fa23d4c9ba82db209d04fe35880b7011e09fc11a801f27e60b041188237010a06bc20380f50c96194c2da80df08ea02cc1ad80170c861abc35186ad0d6e102c18d807b2476120409f869905ba0c5c7438e831cba382c7448e350ce2157c2f5866109364922205c64b0ca616d4357840b1f9e3f5c7ed84ed0b2a347a205c6af0816411c68f440b8d461ab435884ed09de3afc8238d3319a234d42ee85d908130b7436c9248880f1c3c9ac80011dd609e41af83ff81f20eb623680de86b71ac405b808f04fe0d6c11a435f8c96194c2da80010d5e1ab476a8ee924b6334c779435d8d721aec22886af0d5a1ac4a068f551df210946a58e0b062e33da1adc029003e052a198c01f002e4e4213cc0011daa3bbc7698ec104f200ec21280e7063b4fe404d431b89da50341618fd6858b1ac41618f51280a0b1213ecf8105863cfa13bc0010d623b543d98ec68423010c03d41b59d6a1abc329864b0d461ab43588feb0b6a10246688d1f1a6a34cc16e84ef0db21f0209fc6af0d62332c3d48fd705863d5a05bc0b724d102f616f86ad0d6217846bb86db081902ee2f0816a816f3e5c7c180b726ce3e3416f864b0ca616d435885e11ae23e042d18f94816f3e5c7ce84ed0e463e32059c3f10ba24b8403d409d80023b3a04cc6530c963fac2da84090815001e276902280031ab435880b300024c5c00080b30d5e1ab4358813f0122001c0c4802b274a107a003c001013202cc35686b1000e4c747b14007800e02647af86af027e4a8c7b683fd013a02f405b80bb00021b7402b86530c9616d49b88b4515fa4d4c98680050eae0f147ba413f800202cc35786b1027e02340c48029269a06d2106c7f90e6506d604c816f8dba506c7c1413f800202cc35686b1263a12ea04ec001013a05bc09f80b3264505be00080b301d60d74203413f813a024405986af0d6205bc0c4802b083e) (q (ReplayFast.packedGroup 6 0x496a390c05103f51c4635292ca8e1f0f6c94c470d8d624a92385c06125251c26357928480db015c036406980ae01a2037c05700dd01ae02b806a8bc71a9c2f144f98d5213e227ac6a909e913c635484f08aef198c2bb4171810a05c2104c05b0411026e041809a874701741d143a180ba0e8204bc083012d0e7e02e839e874b01741d2420b80b6082a09ec05902791c1e23d922c857b199c15e42bb8cce0aea15fc667057d12c633284b08573199c15c468f8cc21a3a171c6ab05c513de35484f689e71aa427942e98d560ba2173c6ab05cd0b9635582e48af3198c2bc45738cc615ca2bac6630ae91c1640988088e07204c3f445dd90421772380c8210f6d1bfe41087648ddf202c3a946ed90321cd22c6c8190b191bae3cf879c8dd31e7c3c646e78f3e1dfa36ec79f0ed51b663cf874c8daf1f843ef46b58fc21f52351c7e10f911a863f087ba8d3f1f843a5469d90061fd234dc8030f711a6640187ea8b3b20b42ce4643905a1fc231fc7910f4918563ed87548c23206c3d1460f90361d42303c8290d69177e41386b48bbb207c35a45db904a1ad22ecc8230d691676402863e801f1c34007459b8e12003a2c7c707001d163637f800e8b1703bc02193108b13199c9de45878d524fa229dc6a5277d125e04784968a1f19a4350450d8cd249da285c66924f1142607b9258882f024420b40b5811602d2058c08b0161141e33585888833024420c441d8122107210ac0630429084e0318212846b023c11a422d811e08b2117c08f045d08c6047823089df023c9234233811e08ca25ec6ad0ddd12ee35686ec88eb1ab437442f98d620be222cc6ad0dcd107e35686ea883719a434c440b8d5e1422204c6af0a15101e357850c880b1abc28343af80ca0eba0a5c061029501e602f807880ff017c03f40af811602ba056c08b015905160308144876b19ac2c343b38cd6163a1d8c66b0b150e76335858c80f7017c03d435f8cd21a6a1aec6690d3d0d6e334869c85ff1ac417f42fb8d620bea17bc6b105ed0d5e0469236830702340c14181811a06020c3c08d030d0cc6357850e863701941d842dd80ca0eca003c3fd000d0b6e000938e858b0da494342c1808e499a145c0f726910866031821884fb0004779427980023bba13bc0011dd508960008ee8843f0004772421780023b72108c0011dad083e0008ed483ff000476941d380023b1a0d0c0011d81067e0008eca83130004770417380023bda0b7c6f30da505ae4018768829301840a4414783421b440cf413f8bfe097a09dd0df031a44aa096c14d059d030603283b480ef1b0c368834a800f00249a1800905061af435d86ad0d620cdc97392e9019a001c1608173034a005c04e813b00ee02e605c86dc80ef002497392e905061ab43588337000e03340b98017013a04ec357807700120a0c35686b1066e070c98f80c0800f04b400386af175104ee329864b0b5a10342da4007825a1b7400482830d5a1ac4003412d80124c7c2f08fe081c3148c6114007866e070c98f80068183001c7b340b98d5e1ab405c816b0d5a05b40a38ae281733a1c059c6091d0101de302852680133e2c7c68f97027e02cc9eb820f00c6002404e816f03a601dc0a680c100b206cc07080c7037a01ec1db84611e3a3e7407f84b701710386004813f0d7a4f5c107809d00ee053406081b300b205bc031808d0d761abc3589305031206a407e80ef00f60edc23080e1017304f439c87f90e5a1eb405c925f07ce3e447ca8357073d038625b93df1f390306a04800881673e347cb800925da1adc35e813f069e33743b181690dba02cc0448405013a074c03b814d281206cc09680c701c204ec060412d801204fc32586b70d7a0d3c04e81d300ee05340b7805f0c8601ec09683f10d320b42096d2ed01661d8ca0481b3017204b407f8f1c82774bb4059808d0d5e1ac40c480fd025902e604480b8825b06cc395880b0e6e04ec1618f8080ef05bc02f86bd0d7601dc9d480c70259074e083815b268a4b620e6c265038b03c415141b580560e620d7c08d037a0ffa0b9c6b127c504fe004809d02de03d402f808d0d7a1aec35786b100ee04fc160827f046a00a40c381a927960a8a09fc13f001105be022808d0d7a1aec35786b1279d04fe0b4816e825b06a498240b380b2016c7a2400980124f5c0599268817b018c40040bb805a0e62059c00927ae018c00086bd0d7204b40598ee120563ff47f185e1027e03dc05d807b008a011c02187a704be3e8c99c8a9681773ff40008ee107e202f2059cf970012018c04e80b301ee506416f8173036a002404e80b328320b7c0b980ba8357075410040bb85be03dc03186530c9601ec1f885ab017502ce00493d70d6e02cc35d86af0d5a508a0b9c6bb0d5e1ae4358804500861e9c024933908a62aac5568403155104b6004800102e604b47704173801200040b98eeb025b04b409fd425027d05ce09f800902e65094096c0f505024f5c35e86b9053e4f24096826482e700049eb82251dad04fe7c68f9700124f5c059412d81ea0a0403186530c96010c03d83f107ce16ac10b40099eb600247c640bd8c3640ca05bc05f008e01ea04cc001266900267cb80090d6e1af404c834f035607047c08eaf1e7e0b0c9f58cdd09de1a8c35686b1017a4f0a004cf9701321abc3568009016e06ac2a0846d2725) (ReplayFast.packedGroup 6 0x22c40a3891d10a922c608b8f3701a2033c066801b011a266c4138f511e6222c248ec83d1e8a0b7c48e4f7b860e3dde045808f04c609742fe8f529eeb16fc33a92449ecf15d47abc6990ef53d3615482ba9e5f022c046814685870b0c448499b86123cb24cac117034d22d62df88b4923b02347b38f449233087441d85111e5d21969448588909b21840b6899a909708747b042c3825623141618f3710aa20f410e88be9093156c2ba4845812202342958408907b023c7ab883d031a448241ec08b011e435241dcf4d10ed20ce2f689a485870c2406880cf019a006c045808d1e5a051c413811705924f0437389950d56198416142c9923a135c488412b859a3dd409542c38bf2181a09cc40309e104ae1668139025620f449a84c7127504e609c82c31076048c42242c3823e047448841399066216c090886482570b0c01182cd002604ac7b4808f011a21144af8911055a0aec3ba8781135e1a0409c8f7705910b0e42a889100460b34009812b019e00949948f691092212c156808f011a246415d8775109a3ddc09c82c3139205b488d4f77a22a0b7c8884919811a246448a816d02724442426c2ad0f021e14172816d13921a0495e484b855a023441d884b057605b43ba911122361e1416182e49093008c16680130256033c06193111ed20334048808d109a1024424852b066e20dc26389d7062e445c0a99068909b1444424c849109a131c4e648498982136442447cb8dce1f2a7bac08b0046004c0468131028d3dae009802503f53d9e7b382c322793da6066802302953d9e04691549ebb1be437a8f5c9ec31aac047808d05d23d843b64f65903209927aec951062e285a7adc5db0d3215ca7abc08f011a455a4a6c94d062e28524a0c9eb062e25027aac263019e030c1514f53802600941004f518bce17c44d24f4d82da27927a5c6ab0bb93d1e2f385f311ed3c663558f189e8b022c0469159224a063486c4f438be2177a40bc6e7102d3cfe24a84509e7b0aac95f4f378046004c0994f358a4213ca798c2ad0cc21aac26b92bf122126564cf84d713293cbe4e084d713e93cb6045808d0a320692793c0cf01860a7a791c7150bb5205e40b868e9e43013c0584f1d97162dcc1bc8b629e3317b410e881d0f0a0b8a0f1c1e303ca197a78ac6c50d7e1adc157865f03ca4a7a786ceab061602ba784c0c709253c1e07c84929e03039482e4eff839207ca77dc04b1df53bf62a291b29df703c412580b09df309fc14f482b8bde3afa406c82b10193bde24e84f29de7156c2bb4eef9dc2037c046929e9dd70a4492b48158e2a2052774c2cf06b53b9624e924e812f4fb404b4ee1811e0a1c06f411382264b5a3a0c1ad02e21d0409e4edd80aa16141004ed78de6116276ac39d0bf617f405a4ed383723b3e086814a9d9706ec179828706590a9607880b0853b0a94064829c8f2f4ad43cb4ec78a3602ac0d44ec1963a16fc58b47ab86a21eac2aa4ebf8ab215d275ec7e70ae93aee28c854e83031be43694135820e0602097c135002a04ba75cc5ef10393ad614383349d6703cc2494eaf859a0d6a1cdc5730e061fca1c8c39100320e6a756c5db0e2a1892755c0f30161395e1b183929c170aa437382b89ae7196c1ce4d718d46177a6b6c5e9155113e629284f89abf0c4c1734d4f8be22a926a4c5db0d3a178a6a2c6590a0e0ed402a83650725350618782f89a6714540be840a99f70a9c15d4cf78ad200ba673c52109e9338e143833299bb11ec669c5f1085933462b48567005d332e18186d298470a441214bf1824606425f7c69d0bb52d163c2874495bf2074155878505d12b7634d87d2955b0aac1744aab83ae08ba552c08901062a92554c089010e2782552c47b08592836146834e94170214041818e93c3156c2f149cf893a13da4b4c28705e64eb2416c69b0e91118604484610dd920a600a81fa904f146c96a830901be022c0d248258a26101a411c04f015d20862cf822306c649ca40fc0510401206e1d08eb100d920663358200902714640d4480b80720efc1d08eb100d520261e483d523e520162d191089007010c0574801811a14bc29580df003a060a3fdc5ff08a5154e28083568a9b154c361854c8ff303d43fac04924c91fc6073803d0852026a3f5c04b02611fa601b806c8fc313a429c436d88da14fa1b5c36d06d6197a3efc28306861f523edc74b07251f6623583ae8fab03e415147c9806601a23adc0510eb61c823e0c3470da51efe964833a8f77005498847b983860cb23dbc28305451ece19080de8f570a0c0e183fe8f5304140a547a788e603023d2c47305b91e8e23992968f3f0aac171479d8192031c196479181ee49c22ccd1090b32443a3c7c02d04011e3623592968eff0ae43bb87950675096e35a84f084b3096c12c86d28edb1e1440e476b86c24a5a3b4d2a903f50836106858e8ecb0d8406047638e3a01b23b0c59d0ee909861aa83a084bb0984367825c8ebf4a2c2bb475da57213c23adc02902651d562c281fc8ea703cc22180b08ea30d841cb474d8c0e1bac19e474b86ce0d9432f473f8de249b239dc6a10bbd1ce600c92748e2f020c9a3431d81060c7202ec6a50e2d001602e80048e6f1a949b7473581064fba399c66924fd1cbe2db92a08e5b1ac4953440d80ca1032395c08328051ca6139936a8e4f1aac9d947238002))))) (q (q (q (ReplayFast.packedGroup 6 0x4232472c05f20b9237e06a805f003e08dc116897720be08e483048d3803e3ec47ce83b71f86110422184331eca3d8406a806500c2017c3ea8fc524c2234c18188df10fe23947e5823f211612e48374817902e3d3246fc05f20f5234e7d883b71f8611047b28f6108663f1493080d50faa007c7ce844300be00740088133061608b44668fc700be23944bb8fca919b237c46988cd11ea199435593c10bce4a227e5c06500c2017c83284b920b525de11d823f210d23964bb829111c93f1e8319089047a42427e2c0d501a61ac4356833300113f0e01080110cd60e5a7b0c3b701ae0354062806500be007c85a8f6107820f1c1dd90b9217a42bc7ce843f0a9e1b0436286fb0faa25dc248909908860a4413388e4887f0084008843f07253efe06a80c5053d09de06b806300be00841708007800e09da7ddc63105753ed61ed83df244d3ec602f80651f6241ac030911902be054c42384c310853ec61e4805f20cd3e8e1de90ac9f4315942834f9d8b0a207a2d9c777057d16be2d9864d0b5d3e6e8ae818d21b9053e03280612282053c8944f978bfe02ac22a4f958eee0ae27c8d06720ba063483b4a1783de17dc2bc481b803a00440a681311ea100360068003103518461828a1686ff00e4035837f0c221c6a7c6c5fd25393e2e2fe86d2840f508438c82070dd91dfe154877e90170d544054f838ec20ae27c0c82b1eff3d5c15c4f7b81ae034c29f4f6981ae03142e684949ecb22a445784c111453d86032806100be41d425c90b49ebb12e44544f5180c23cdc02f907c9e6f448c0a7913e9e63007400881309d8f0c54388833b0dd71bac4184e5786163b1a50bc51502fa068a50ac0d5018a0a8a508c301069d282628a86d293fb01948d149eb80ca018c4f3c5650b6127763658f64800b001410549d786060be21cfc35507760e7a3e1c1c904f6082a3b1c3a1017e082a23fc47f0ec61f0a4e9c04301de01e2280c50125ad27360f09328815b02b405889c9860a49421b8c3710cbd270e0298398822304440a549c181de01ea4d7c051073904d60cb8134934f122c2a849a586160694409810725ad267e1fe84088fa71a743e9498d8c861dd24a6c06100be057a0c7c7cd031d251e35883010da52506343845892771bec94d4935808a01f248ec37b1233156c2b948fd8a32154247cc66310f24a342ee823f0ffa189247bc6cf0d9a06940d1804b016121c62b2887091e71a843f648e98a0e0ed402a8e5690fb17e404a88798bb61a6c21848778a4213c2383c73b0e0d219618585ff0156098a1c6c385071a00ba0dac0150369218618a833c816b013c05a484b8cce2192422c8bb0c0622fa3ffc7030ffd20ce2dd88ba86bf1a14164c6f906bd0b0e2ec92b5057105b628e854680ef2244095888d05861bec03b816d06b623dc342868311e6183447e416d82561bec4cd80cf019a023c0b68877043a0d6c341833710fa0c5c8ee416d82561bec06880cd011a0b24274816d06b61a0c2a09175106608744e98525142920ce047808d22d10b2609586fb1ed20b24419821d012202344f28511080e193c1ad4833819e033404788e923b90b2618788571336247203bc2c31336223403b812b11f221e416485171066279c4228a170c0a2842419c8f90be6266c43c82ad02da212c50842c9934e0254164821d14210b26045808f21e10b0e03b82c311f2223415686ab1386199416488610be628444198f19142e0c3c7ae886d141223be343847490e317241da486d8cfe157c9244869861e11d2430c091011a126424e882513cd20ce3328331855a0c5c78c42c981a2030c249812b00ee0b0c47c89fd134e023c23d8a11043a4782161c2c306121be409580cf019a0d6c3418832858721c443482c310e204ac19880d1019a02344e4853910d90b0e095886105860b22430c87110c21a0c4e489cd0a42275a474d26d066d238e048808d0a2a1022438c8710df2034406688e30d0623a429c845891d30c24045808d0a2a0692471c30902561be406780cd106521c6446812b01a2033c066808d066214e44308683066e21c48ba91fd062e25040b6887c90e321c44ee852313d521c628f8525140521b60b6917490c304ac1644857819e20ee012932886631be409582c306b50b2637c835a858703440668091011a193c341853f066101de03b8935098a24ea03bc2c3025601dc10e808f231d01de47489f513820b0c474812b059201dc42a80910116023442b89a50bf20254862883b108a102450a894d11c5215e37d84db131a2136243855490670cdc1a6407782560b0c47482c90122023c43885110a2e215c10e807710da20cc4304077855a198410e85ed0d563c643038f61061e1b7403b884c90af0b0c474812b059221c428b851110ee022c04689a51076215a438c87111de144c4ee816d13ea0ab42f6884a91df04ac438899f012a022c047808d21e2246486242c993360b244a348338806477a413c51b08a10b2615686610d56034406780cd0036022c0468147104e045c16482bb0dce181c2fc883291d3135c26589ae91c7147439b48b18a7212ea03bc077012a0a341214857812a4312161c12b11c60b0c42b80230026233c099812322450b0e4cd84d711dd04ae7b4812b118a0b0c44888b111c6131447448b19162223248ecf37123922c67bd80cf004a4ca41a1808b011a) (ReplayFast.packedGroup 6 0x31b2820c1dd050a08d281ec3e50b6a173a81cc683083d375626a84d70982375252cc4d509822962819cf3714ca40be2658a5ca0571a9c2f4902aa05b18f415d4adf8d562b7a815c55b1a913f7e2f78e9c9dfb3f7c2a28efd095e44ba7efcfdf23613166337867518b140a626b90278982327a809c6a50d4e32fa7efc4af22593f562f785e7196d3e062dc8f8088ff03ac23f49a58a322692056c6b101591c5e072871693bb1b1c4ee4801837a20027cbc5e91fbd3dce23b8fd4813700ec04d44bf879612fa2a5c3c90a9524762f4891c9dff00dc77f474182061d0227cc49f09f13db60ad82ce8e6b00cc39a4f638a2a404a7afc51b1f2d3bce2f48ef2905716e44154f0d862a1c42554c0f31e19103607a840c8e57038c395470d86021c32384c0010e1109f604286af01123dcc9518f6d010e3d8c9eb8f5f0ca6192c55441878d5e1ac40c3802b030a036c11181bb0011074e069805f00ca089435780d70d5a074c2a0827c8a0306f4280476f8de21dba4e0c0431381154e0de8552a0471bc495d44ef850a13ba810c43d04a22fbe5f780b1002e006411780dd0831407636686c108b212ec32782f3081500162d18004a03718e427b501382fa1022808c6cf0d9a40260be90058816197494f4aad810a021c5564bef8192032c117802d08312aa62d185b5117106460c88123137d2a96179834e93db1a9435489e892ff02244e8922f13c5090e121888691b7199c35585da8487090c45e476783de0912121c5e50ece090c33386c10112021c46d8aa90c0a180c2f188b90c7225fc4a08bef0a3a1a9c2ed924f0d36277c552852b13d92fbe36089410a3a1a9c2f285fd0bb6493c34d88eb154a14ac47649a18b8e106a4bfc8fb0bfa281a46dc5e50d4e199c5f742438d4e199c0448083010e4904121861d113f176c34d842c8ecf199c36085e50112020c04387670bfa17ec4d188db0d4e2fbc30286030bc626a445c863b0d0e11d444f88f1a482090a44fc30f052225cc78c90048ecf1d9c33386c10bca020c04389a10bfe23c450286a7113e090c148897f17de1a9c0428089010e181430185e3140e22e431d881d0d0e1e1423a82e90646259a44fc6a724811d9e3b388810bfe227a3b3c5e5010e020c0f782450ece4ad436e8667057218dc303500592b60c8c4d44ffd864611d27f9c2810c253fc6014801504013fae0ea82149fcf196c2d847a986aa0e8a006c1490f52059a002c00d00093f8e379841e9fc301440994fdf86fa3bca7edc5e70be217bc7084fd78be6307279bcf3720f937ae2e08dea9d3717042de85c51d353f561e283d69fa33ed46f686031be13ed630486051bd11cbe7da872e9f9f03d4151470f9f6a1c3c85d4fb587923ed27e5cb691bd717145de4de586fa0dec5b04a958b7217042df8dea9527379c2dd8de48a030454280480381de200a548ca91152a0df4549445d81ce117418e4fc78ada00ba19bc337066a0c0494f449783ba125a7e2ca75151207bc53b4dab9f8a36242628daa9f8b13042658d8e9f8706fc19a4fb1898e13342698e3c939717d42b949ab939626d426589aa9397135c26289ca887f0aa4924414f887e053c1e4806100be41b2392c51b03511bbe39286ef03e93e8e2f785789ec34bd41054f5d83f60e7221fcf5d029d0f5e21f83d107ae489a21fd21d07ba488213bc3d72069053e13b843f022e053c02f8061138f057c41a4723860a068a25fc3c31f45074e28e80d701a6018402f8021003a1abc0e982e125b212fc39189c6813708fc04d4f018aca0ed23e0c3490f8128560e4820891eb087491848e58dce0afa13bc8e507920194030914111ea09da4fec68f25a20aea472c8e504ed25de1e383d321552396032806100be239483988f5896e22a2472c4b31151237e1e483db2411152e1ea83df244110fe032805f210109de13b83c91eca09dc2a583b700ca10fc1ea83db11be4872139c27326d110fe4fe827707aa01948d780c5076e035c2488f651f6209dc21f85490a9600047e184410da6239447a8977061621fc148889292ef3ec400e8011026523d600e8011061204ca472c0010da601944728347233123960328a15233110fe2a583b700ca0f541ed921f244a10fc2a7454b87920194472920b07b6152c90448e58dee1bec16842779eca0edc032805f04ee239485983cd2156237c37d805f00ca285430e909691cb017c1e09082901b20349e348df8aaa008400885170725234e85083c1214509de02f907d076e035c06282770921233685b83bb21611c861dd909684ef09dc032805f2102018402f83bb1eba41c213bcf651f623d844bb83b708823f0c9308277003a004400f8721061604ca13bcfb11eca3d84210844308820edc7e188d304ee035406288cd0546019402f88e4919b3ec47b28f6108820edc7e1897724c2007400888cd060a04ca466c44311be3ec41db8fc308823d947b0897724c200740088133061623323b7c683083509de2a5854912ee251c13b88f50edd25de06b80d326a123d62a4801f12761c8213bc06500be09dc930834711cb426c1e3909691a70edc7e18441088610847b28fb11ec2152c2a4805f003e3e7446989470ede09dc930834720f509de02f8277042d1dbe19c828d0ede0c1c133476f91be017c78080d5003e08b447288f520f200ec3b7809a91eb018c02f826d04d6)) (q (ReplayFast.packedGroup 6 0x4fac37c93451c994fae33383fd0dfa3c049ec93e98cce1a9440e92b922124354059531784b64fa4951859f181e4c5a9f4d3e309ae3f5a9f1c66727c6135c72753e38bf641542dd8de909ae4f7e8b48e48a62f11a498b53d99c9e4eb6743849d2759096e33383fd1cee30e42f9825aa7af0c1469590b9a6ee068a315c667068242e4315879495c72ae457186a50e0d4f5638380951e2537a62db85c50b760ed42b28de884b7096c73045778d52199c9d685d90c72127c3818e67184e07bc2bb53d3861e1dfc6954c0f8be217cc607425b893e1aa474b85df0a4a096a98ec6f126394f3e2f985ef187d4f2e33786751a714eb635485df0d6a48bc43b8e70a62f132c9d693171ce14f1e14893c383de1dfa9dfd3c71f2b4914407863b1f294ef63188f7ea76f17d42ef53538d524d4a979c1ef25e54ed69b78d2aa7670c3c3895353903a4ae49a953b18c6e0aea9d6c4cb09c2374a9d4c49f09e149fe290927ea74b0c5429d53a380f605929cfc1ef15f14e76619930f1a454e666918da3062a3a229cbc5211e194e4e0f7936ea72307bc580538f8a4a1484731538d8d4e17629c5d29f05f20a1c11753898ca20be29c3c2fb043635229c2c16927070c3c17d537b87b20f4c1e3921ca6ef045c7a653758452099267dc11719f54dc62658e26a6df199c979536b862a495a720c6671c824a6c60d508ba11608ba9b4c49f18291c4e389868ea6cf48bc714536583de4d8e18a877ea6bf48bc715535d893e38a29abd22f19094d5633886731cd54d4e74a8e6f245e3a129a8c6d10a32060c94f534f83de2bb29a6d28b1231446635286651862446461c534b8d4a199470691191c114d2635286651cfa446474553478ab61a9c332843f17cd422e2b4908aa67b1b9c99e53458cca135c89749c98d6227229a1c5ed0bbd4cfe2928e5ea67b18c415c533b8b6e4a6e0f7929aa673190432285aaa03b060c19a82faa023407480853078d4e4c1a0bfc17f0656102c327841ea66b0aa433f859ca66717a42f68bd699ef0ecc283838f19ed4cc69858d0aa65f494471b4f579eae0afa996c4cb19094c9e182851302fa102c32c865d0e5a0e7421d81a4a64b196c3965323898a136c6e852f58d620c140be92f4a63f414c74a4caf8c1a32ba98ec68308b14c6e7bf8576a633131468953178cce1a942ee880f278e16dc1f9530f83de4c2e15482b8a60f0df42f586650bbe176481586a10e0610bc11e8f96a0131454182900886e30dbc1b848e591ca181a982c30103014c0e26284d71cbd30362f48c0c979f17b42f58bce97df2fbc182930182fa069297ac40b0c8e1b4a979ce0b0c0d384670885f70bea303a708cc3f0bf23842606c5ed0bd630320c9c6d903254bc604a85df0d4210ba977c4cb15794bae15492bc9be7132c6f952e9851a097a6cacdab1b294b862628c96a5a713047025159862a4562968c37d0d47048c2ef92a505761a8c965c63d09614b2607980ae931b26342f152c1861e0cea95ec1e905714aee328870ca54f11a420c52a58efa1b9c35186070c6a12c2816d02d096143c62f590f0a2bb457465f52a186d211bc20c4acd898a2b3294dc6a70ab617a49458574822b0dbc08a92910445332e3588ccaa53311a424a52938d0a16d2946c6790a4a0172943c22308d21152942c0db066949fe2918e54a4f30c1c0c04cb98cc2198c65c52778de240e24c7c14f131d262e0a7898aa4eb09fc11a5271805200ac11a80dd0445477e06c80db23bd49b6143926983760cca933c02b003204c2932c02925ad497e24d8704a4bb0aa415e525b87123d7a82dc6a520b5122624480dea473008491c52598cd21bdc3695251899638924f0c5e913c1491e4e7811702d2069a91cc0d7044548de3798940a45b1bd422c513d8d4e157c33888072279489634385650b69487e960879ea4131aac79ec6671e79406e25887d38d461fb2314d01b0c4e18a42f187d309ed406e40e8d492572406a8fed24b139d47ce34385b4a3c307940eb8506a3bf08d40168222a3bb44ac64751b3898a136c6e9518f89ae45d62628e60a2d30e24438410d837204340c1515d862a31528acc7791e9942661919098a0ab1a9482a5141898a2b4289ec80f0d1d44be7548e850d4a4462895c60519253eee2ee85d9101e4ad47dd868ea24b18e46a451118b8e159488851238d4612c2890c5590b7217bc7ad4f018b8e3c0288dcd710961446692590d4a22f393c88ac4c11ce1444634285aaa21f18246da51098c12392252cc4d914b143c62af8d48a1bf48bc71350d9899613846e050d5893a21da862c1230f2d1cbe82184c3192d1c3e397870e8f2f3d343cb8340a17b48e478650b986824f6434750b5a56a1f42857c019040100360068164a14716fc922509b8532099a84cc6f5097506063348180a12f0aa4436508d8c06392a845c1d7073941ee2da85ad0b964a5a83cc47d1be141de06a802ea0eb172c2d6507389aa13046e9507187161152832c6671cce39c468a85ef0d4a4192837ccbf0a763272835c38f03f20e72834c6610cca3242174c63b05d141962ec905da56a3d3282dc5bf20ab177440793c6a0a713047374d498d4e3522483c14f120d18ae31585dc9bdf135426b8dee930b053c4c2504f8cc640aa48ec5c11239371e71284c91b8d41366e490478992389a6bec4d5098235f2821c4d50982) (ReplayFast.packedGroup 6 0x3fbc053808b0d460c1491c8223260a4b0406e80db0052422c0a582f7253e0d140ca89c102c54fc665f852119514fbe1919022a7d7167c9f4c47126394f8e64e84cd148d4f7e35486a719514f5633a867318a14ed628f8c9ea75b11c429f5381a70232b428f8ca0a703148c2908c94a6ab32c49a9c60519694d2e06a822ea69317e463f534585f20bec04792c0a1bf445433390df248d4c96046808f05f5437e31e82a921bd4c1618292c1005e05e49c552f1a5e2134c2738dd0a5e3296c2678a68a35746ac2a291a8a5830abc158802ea57f19d43398cdaa50f0be43288de8a48f199c95f522ba57633ea912c47d24693606354881d2572161c27b8d81080636628b4c6a71dd544661488c44a22b1aa43538e84a1bf348c68b8cff1a6e41de28f924ea0cb1aa43538da09fdf4a1c2294f1588a63c4e07984949cd709fc1174def8ca211d26f4c6f51ff9354633986751a2135060be83050d46104c36f86e31e2a41dc95b4cfb8dea0c8c20f4c0f903a4ae491e4ae386c61062570c4030c552b6633586b1055e15a432f4ad18bce4fba55bc5e70be630c2559c5e727e12a5e54b85eb0bda304254bcc450bf2386a4dec5c706b926562f38c0e913f148c6c9487782d20be23cbc3b5264a0eca380c0d903864ada37fc5fb22d11a8e33585fb139118be0f4930b1a3118ae353881d2572176c34e852119ce21dc0b486390c5e178c02e821b270513860ed81fa88731a943548e8685db4ac406f42458cce17642ed92b502d60af412280931329096e2bb82ba8327064c12d82ed09c21c041b78d3303264f3c1fe84390c564d241be934a8c573a7c1be8e1c89c3146c12d819305da0c14270817d0346045c260906489c30ff40c993cf04b60bb4570866709c24eb22bbc1170345138633386a52692176440e81ef256a4ae486a930b1a4110e60c993cf07fa10e42bb8e868873199c352881d257243545d4433f8cba350429d42eda79e199c60e8e4f1c8607bc19f851520120bb45f7433f8d4a0ff486f8e3085db146c4de8c1d060a05f480484110816389c10d865d05f20c3c29d92b1105e3b8437f83212456363212dc193279e30e474b8e8b0d4a07bc9da41938cce0ff412d837506c60cfc27090990d460bb460784191aa20374065846905424c740c98a9715722acc148847b201e1c1a0c9c4d7032636da176d09906ea19ac2fd8439071210cc21d82ed0f7a199c3158123254a048c7a684d519dd18ae26a8ab685db199c3588c1d1fae37246c6847d052218ac72686f120721b4c18782ed1a16495c3bf8f13047a3fba315c5c50c551a8e1ba86671c7630e456c85f302464a9467d44e1867e096c1b183750cce0ff42708c0f016a106423486a3113e2b8c5688c471c3a11ec9ea46a398723a5c56c8e0d0d4a4bc2270c33f04b60dd42fd843907121a8c83984e08e2713546f844e18cce1ac460e8fd71c9e3724352847d0bbe1b5c2708e4d260a1a94333829124ae1b6c2a346a38cce38ec61c8e9715b217cc35286a2867f096c1b18091060a0cfc84c87971bd24a8420e841902fa402480880dd256e125c11791e1263a0c3c91285b70e26463c5e34713983a3634726829126aa1c4a6f4c66b0bf60e244e486f11bde37242708e4c8f2f445419fc25b06c61c042fd8389264e0cfc3cb8fd70f7b17cc26a8c048f2f4a8c33585fb13920e243cb87bd0df237ba3dec3630446032c06e92a30cd617ec4e4838907fa1bf4150911127021ef4570d119188d1ef6219866707fa0a443de8df120f23a9480787c78b7a3ab23dec6a5103a4ae486a84d51bad1e5e7278dc909c24faa19fc25b06c61c043338e970d4a0cfa380c41d0a2a2fbc804433f987217cc71d830506ea0ff42fd843908764c9c73b849d0bb220743e392b9248e12c212dc3fd04b639ac84c911515c2303c6a88a8d09ae064c2608d988327048c1fe935305221e5c0c986f120720c3c67e833f27b21c043ca41939c364f8c04a81930f7935466078c1d1bf22b146c693d9052235443de4ae1a1324c749a28de909ae2b846228db702460a443cb8d369bd317ec60e8d8d1c9a0a4431585bb27be37a288ace3b22ea4c7474a4e6b84b6199c1fe92c11cd6227c88a8ad1981e199c1fe86a50bb2177c95a86a115a2048c26093e927b2309a9f4cf4d19f92b462608ad0a7c7311470d93d988f60254216489f981e30747278df9158a1a9423d8095113d39ae9608e6b1fae17cc9a9c4c1184d39ae960911725824f8c9a985fb263e3c0426086091cd54d4e2fd8e4f1c9a3c048845305a60a3632960c25b1c763a5c56c8667187217cc35285d9256a048c67dcf4d1a55096e182825b19f614540be840b0cb219743969011073933ee67d931d25824d167eb85f309ae3112960d31d19f6199c1fe92c126a63a12960c4d725814c5e08b816903454b0633383fd1c621aa486fc81d2572437a67dd099060a199c04883fd1c7639dc61c8da90d5217cc148881d0bba4ae43ca89cf02d233ec2cf80dd25824ada67dd0990cce176495a8da9060a146c92b830f034633ec17c425b84b644be28a900917de17ec993425b84b64c5c9a28c0f2546199c1fe93d90cce4fac897911127d14fae726911122114d1612d83050cd61ac42fd851b0da64d149f586f927e317cc62253eba7de4fac37e53ef8be6311a9f5cf010be61824621534587fa))) (q (q (ReplayFast.packedGroup 6 0x2a5c46e85150e8226d435384c10aee345a4dac163060a04040be825b11ba14548298741952e39343a08d0c93670cd495b48e98d4a1a9c75448dd84b6058c54b8667020205f428a83051d2a1a9c2ec92b5217234b23d0c4710831096e080816304b6135c4ca817d0a2a0c142658e270e82340a12dc163060a040428a899502fa096c2628e611a221d063538577855215da12dc305020205f43a085151aa20d144da8c191b12388c683829105523ec452f87a111ba1b0412d8def05f1096e0be8515060a0c3c19d87950eee096a46ec3050cd61ac436981a30dc604a49a283851eb91e860be8515060a102c32e90110e5a0be42db93b28e830c14080851502c619ac35886390a3a1bf436987410f420c3c26b89950cce1cdc6108e4f22d236423d0c30502fa35cc17d808f259e4ada3a0c30502fa199c6058741140636b474b8c3d0d4e0a4492b830f256e032447b4741981605f428a83050d4a1cdc18782f9054e15de2bb92468c7305f428a912f081118ae35385dc8b1f14747b1456191d235142034101820215846558c87098a32522b0c1010ac232440b18c81196641a424e8cbd276a493a2b0c163020241a425a93df0ac2135c2b1cbcf18ee100c2ef86b526ad158626b8c8e896b4b8464444a18e5a1e5c15782b10719049e95d8de88203058c0938bab222a2a5c33385df0d42128424e931f02022e04201924f0a8a10ac25790de83db0aa49234101a22a128498f849d0cce2a5c2ec92b50bbe1ad40c582d91c1e27ec4fb8c3b249e34b498582a903da07ac9238e63096a0402250d1150cce2a5c2ef86b51c7a39346fd840326cd049e09384a109eb135c5c344a19c5a1314729412782c60d1409384d70941128e2b283b0894345d46058b79098a354461286670d5213142ef86b5093a48f404285d9256a20743c0818b05b2137c3a08d110552492415c92470596158c0f6805b020110be28e841e841b0c1433385d910221a3c92385b7022e4d243964171898a37fa093c305031617e40b88b73085e2e3c20184e50cce1aa42ec92b505b213d447088dd17c60aa433a930b248e00fc2b086390942128c6a48127039608322b0c6670d52176495a930b007e0aa42ef86b5087e158c08044f58806199c35485d910224ad42ef86b50d421584154867505721a3c0f4858f0b6e0dd41d883b30c9a3cfc360816909ea147422c45618806199c35485df0d6a48bc681442f96e605c42fc8b8f08062e4c33383050c5505c62fc86a90cce0edc0c5856f05b226dc4d98c191c7637d420185df0bb21a8435a92b51a0e0aa433a82bb057207b40f581010c7212842518d490b1a08f43d08381085d0406354924f0e0a48f40d88561020205c2892c27f069d1d0e28e84f08b1f100c215842f0a8a08f489284f082e305c43a1858e8bf34fcc2fc85eb18394fce6fc85ed18114d2e9258ef6a6931b340d14bcf979e4d245ec5327893a48f2991c017005a0e4a79ac6a90d4e39da396cf3f0e5a141a21cc6a70871383624e8f34981738342f585ed1815383670685f918714bc62b48567260948e61828f3f0bf60ed4283838725524c127ebc5e71fad44f635486a71c61436628d85fb0032029c1c78feea11744247275033855219d41634f3f8cb615a49c54843860a0be417d8927055e210a6eac51b0bf619ac358865f15b20ac4948822308a2022c96080d31a83035419a49f982621c8a4d7ce79093a38f20b1c6a30a3617ec182816302fa27bc4fc86e305f20bec32e865b0562023c2038d41014e0e3c4d781a693f30c140b1817d13de35cc28d85fb0a7e034406b841108e627e4412838707120e3c32786590cba129c017929f092e47842da85d49ae7033438049f988da104422549ef8bf64c9c7b149438116024406180d11e7d058e0b183890689249e046801b26890d161a28dd521b240ca492c05f02c924868f08842921b4b0417b4345868a4c8c4f74843a6964c121a2ce231c7a133c6e2422b811a00949c541638bf60d147ae81630456246c49284d71219058e2fd81631eba1bfc1a286892472249c304892082c7146c2fd884302c50d16351851b0bf60d1437a89f90dfe3d747f7822b014e00744a18d7302620b4c7a888470996213a6b9c06100be0b440b249f9868a146c2fd884393b2210a4f7cde10986398a4ecc0c52115210e7ae822b8d46146c2fd83051fde48e404580a70ca21b8411582f6868b1a8c28d85fb02c61bfc37e8f5d1fde029c1a28689247200744a1813105aa3d4442384c110850d162fd8f5d0a363fbc04580a704564fcc37f86a3060a1a2491c8ad900be01840b2834505ee07ec6b949438cce27e44da89d913e2250c4f7849d055216ec89e52398a3617ec7f793f30116029c56c9304a06738a42648dca82c7058c2fd8f5c82c748e40b186a30dfa146c2fd83051fde022c05380a313a608ac8459305258200a417b813127fa0d146ea9032a47317ec7ae81630d461bf428d85fb060a3fbc04580a70146274c115908b260a4b0401482f727fa04c497883451e6e29ca845c0d724721254225422ba11603541159304a7e70c1432c865d09520e740bc872c82c717ec0b18f5d805a00642b38f5c82c71a8c37e851b0bf60c147f7808b014e028c9f9844b092a035c06e80db260a4b0484580290ad20bdc94f814b076a0e741a281950516058a9f9c5fb0a36) (ReplayFast.packedGroup 6 0x2cc6478665197e10e463285dd105e3c3462a45278cfe02cc293467f8cfe02cc9aa467f82c619fc389c38921b217ec08083050b9a1e5c1da808d152d19fe30280b3192602cc332849d19064e04927462f88d2167a2c9c4d50cca2f3462d85ed1e463622293c6051959138e95c84f2896b130c26e8a68859313242718a5c82c702cc0b18c710e5e32220b1c16309aa47720b1cc750c0a31ca059c30502c602cc2c986f90d4612d40be85150c720b249c58723002e00a42858130859314540be83050cba19441588407059211c41668419003204c40d144b582c602cc9f7816301661be4351859313fe12d44ca862f0a16149a317c4390df219fc20d866d0d0a445c31782a926f119fe2608e58896b10e425a89ff0cce17ac40e92b90cfe2e1c201860526bd19fe33f8403245e43545d0467f8c0a2eb225ac1630166164c4ff93ef0df21a8c21c84b51c3a37e467e8e090cf60aa44ca862f8a42127433383052492017440e8557061e4ae47068169271219fa285c2cd0a1512d637c86a3096a1be4342841a8b27083405989ff0b9a171c9f785930c0a180c5e24593a11613547e844b58c0a180c70c40b3841a02cc3b789ff041a173425a8d7d1af613246c344b593fe083405986f10d4617342e385b7132a199c2c986a70bba1ff425a862f08f613542609233180518be4ca85dd0ffa11ec312829115e5164e839904c8ac3013c0d345279c4e133453144b595e248d423e86031b79128620186670d4e177c35a86070dce43c498e90230a3a0c3c27892570c7a08e415c40b3860a1c4c059851502fa18e46b98f65071e210c32e8407012212d425040b38e2627fc05985270b2618145d685650c0a199c21c89950bbe1ad430386e7060a15842018707245e0dd431783b08ac334042b081690e59149e05984390e261f1c302908d0a4e199c4ca85df0d6a181c37383050c06386469a8a03264d24861c683b48f8f02cc38989ff060a17ec86c89b7011a05d43e383891eba0ed4490865b25e2350417b47c78bce10e433389d9127a376c7418c351b4a11f414887c6927b10e486c89b70bce02344a189d9070e05e40ba85fb13d6196c9608507127a07a49b749eb887217ec86c8921060a0bdc19a80d519ee07a49b7860d1a3d276633385dd0ffa18144ec849d09aa33c484b8dec93b3392c6c88c2113de37324a1d0d90a3617ec4ec92f107691cb62c38e07264e38aa059c4390e2627fc333820d0166164c4ca85dd0f2a1cb46dc8c470f7b0a441a0472d8cce177c35a85dd105e1a142b287bd02d219fe33386070dce0c1433f86c1083519fe3968507054e4af22c9c20d0d0a27ac2b285fb0a36436437f8507076a250c1c3930503aa16b2059c4390cce27e44ca85dd0c0e177c3fe86e70d6a422c0598db9188e38747528e871a720a4423d867f093a18942c9843e81670c140599379140705a479f856093f317ec86c89b702d2280c0468b0313f1280e7eb8ad1156e148470693c5140526de2fd8305136d02ce70680b296070e241da8a979eca4bc24fcc4390bba177c3fe86b5211627e47068df11d4a16f454b49f99d0236846eb8c3113df16f46c447bd8f7a38346d08d21274a39623dece311b1a4e5c6854769908619749d684068e2708343b489950e261a9c2e385cd0b6e27fc33385dd0ffa18145af8d8916051da610685cd060a17ec28d89430f7a05f44f78f3f1ae63dec4fc8769073a0e1c960884293f3146c05381a490874a7c75a82f88f7b1ef486c820d0d461a5c348851b0b9a17ec4a183051e7e1da41ce8387108627e432e92c11ed237524fcc51b060a4a7c9c5828700523f0c95893a313f11ef64ff820d0b9a1c4c2e385b702d2179c35386670f7a177c35a8d451606383457b4d458d4e199c2ee87fd1a8a2d7c6c4d23508fa3f426a2c6a70bbe1ad43068e0d174d1ef6302908c8e27083414e85c70b9a16dc4ff86670e26265424787bd0c7214746a286a520f236e46238291201d1c4e10685c70b9a27fc333908b0f7a27bc28e87131b1217cc57f47138d4a1c4a6c4c5c70b9a16dc6a2c5dd0ffa20bc54b8a03a6f23c3488747bd93fe08342e3908b0b9a16dc333843914061ef42ee4a03905e280c6188bfb188e4e5c5f44a038ffa280c88792251f692f3e014802d09512a5e6238a03a0f248d46dc49ff841a27fc9f7820d13fe1dbc37886a31816199c2db85cd0b8e2ecc5bc88f70d4e3ab423c86031bb927fe5db89fb8c0a2eca2b0c2a926160aec0f481172692141a250cf3f094215824fbc6031d2526de3cb838f070e034c06a8335108526d63048e90871f146c2fd83050f2e0e241c78943247123de57c829116a908360b1820d192240a4659420d82c608342bbc4d7265912d6182825b9ae623dc065853e841b12d40b1c10102fa0c1412d874102c608342bb90530c0a130473948dd8c0a34ea2bbce4d0c0a3942106ce950c0a3a620b1c10104b6058c106830502fa1d044ca851509ae199c2bb86a70bb24ad430290b91a1d15de7278d0b0d4a15da106c101060a05f412d820d0e830c8c943420d860a040428a817d02c626543a086671e7e237435385dd0bb2203c95a86051a5e27fc50182a90cea083434782b909b60abc15885b703d2378c1c683b091bb199c74b86a50bb24ad49eb4741820205f412d8e3b024e181471f425b82c60c14080817d04b6)) (q (ReplayFast.packedGroup 6 0x285e33c867b18a127e606b819313f227aa501c1ef048927e6182851b0872068c08b89f893ff091c04981a493f327bc0f781ed17d927be33188e493d732842608c92913f148444f491b85223b1a0c9c0d7032623e60be8305071e197494f88f91ae6210a47cc51502fa2fbc204438f8a2a05f41828d33080e35cc9d641938166064c19fc5e7279d064e19f80d707060e3c182817d0cba210c0be83050706197494f8497043608ac32784a50cb2199c28a80b301b61c04204907b07fa064c6a4855f177123c632e8162904b17a49e7438f860a05f406b83830cba0e3c42144818d4e4d321c7c17d060a035c1c1865d253e086c115833f0cce1454380840907fa40ac0c9433f81ae02cc809838f196e322c99986650bba20bc0598cbb02fa0c1464c833f070510f609480a7034d0e3e06b80b3060a14547ea8663202605f41c1864f0cb21974252929f1086086c24b80db034a41ec049838f161210f42608bd2887b0a44478438f9926323c3068c8c82c714540be83050456210c3808162870705f418288251a6610446b9853e82c710f420440d7a7de02cc334838f0de2272406b88b102c617941c18b5709022bec378866913921794333872287070e0c47c8aef09922bd247cc29103de199c47c847d0b8218944f58eac91f327640f786670c0e1b9c9858b2487070e0c832891a82c74f7c2f2816318c62f5c39186651915058e0b189ef11f22f424f7c66327be1c8a458c6f10cd2272428d830502fa22c24f5c7fd0c663af24ecc6a90d4e375a4dbc2a9109307bc7bf884887070e0c5fa491b8cce07bc2ec92b50e060ae431d82a90aea170466b4715852248d438a833a8fff1ffc31248f989aa2f32240c6a90d4e39f21c1c4d517e50dce177902282c7316c26a8c5c81af0e3c378866913921794059816301ae05f40b4876f0b6e199c811830f06e62ea435485df0d6a161c5ce43738cce1a9c3a6837315da1a9c333929b0bbe365c35a858686e7199c5fb929b1b3d035e34186f10cd2035c4e4416396360e3c378866913921794059837302d205f43539023061e058c3328b1316120e0c1d3d24b0b0d058e6458c87190a2f4433185870d6a058a1c1ceeb17a50dce3788669071e272434180d791f2246c06b80cd01a226da06bc6f1060a035c1b980d9065214e481c4373a56e0cac4db40d785620abc9f480d707060e2c94840d78902035c32d865d0a36113405392c1074e0dca4dbc5392639246e182820c91f3146c18288b185da19743f5c825087b10f40d242ed8a361fac182822b27164a7c17c801f050e0cac17647eb8a66104420447d388e214e2244c48109111e5e25887d31231158e0f782c2871f1e5c2b1838f0166371a3ccc2b90b6e3d9a3cbc563071e02cc16487991b9223e43f588b10c6618dc6fc8379123602cc35886f10cd20c143cb491b986207bc98d48b18cc622c23f5c6f10cd202cc3f548f98cc61aa464788b18bb24ad460e81ef26611e662b180b3059223e445883790d4e198c2ec87030f3123e61c785630cc631ac3b7933b180122c635386630bb24ad463b8cf3261e30223b4c4030855158e1c780b30ac613545b44563859219a437883050d621da42b1879717511fae18286b10f2e32a22b1c4d50d4e19942ec92b50e06158c1be8799928624623cbc5150c711da633286a90ed213546778c0525e631ca3b4c4d5093a1aa433285df0bb21a8495a856306fa100c92785450855158e5ff8ce9261e31a2250c12103d90e3e9f786690de202cc18286b10ede16dc2e586010da614542508ba90ac6321c60b838f1c5d1cbe1548f808ac719941648b130ed22e94353872e89431dbc2db8797171e0b242b187990cce39043b484a115e51e663018c8c8f2f1aa43b785b7059219943cb87990bb21c0c5bf847b1d5a1fac61f82911b611fae1be8a170ae615646214799859231fc65b8bd906fa11ec47c4797893a199435486f10ede16dc16488b10ed21e5c2ee924f0f2a147481c830f06791e5e332879719c2425c6d747978cca4a6c3018bf88ed32bc494d8b7a8e5f19941be934c8c7318043694593893e41da2b1cd8b18ba2fd41c7c66325350b266068e1084b71bc43418ee8841b1ac49c5929f005200b425481e28203068c3f581a4816702cc0808c89020202cc1068c8f22563214264893d18d506061648dc1099a295a080c10102fa02cc12d820d1962246c2b18181196a0e3c2e38cae8ac724f43978c70896b12d46e884c714b5096e059825b0982327212dc10102fa02cc353820d04b61a8c37886f91eca0e3c2db85c70b9a164a12dc20d020202cc0c0893d20850606182817d0a2a18e46b987690c72083428a86b1060a06040be825a82c71a9c9a1410182c6158c35186f102011c5638a87988ac7058c0598995041a4f7c2b18cb1194631ec644849d0cca4fbc5ea86f118c20a443cb4563a7de4f7c4ca856318fe2f646478c6508f60a443328ead128716dc3b74563a7d64f7c4a18c8718ba2f4463b8291080611ec2b19049200e3c1c07c80dd0541250e37886831162180c4d08ca691632c3424e8665116124f62e6876e9163493c3e3c51d26391e5e2ee924f0f2a147419d830f20711cb637a88b08e470a44389d2570cff0c3c811452785222d3a0b1c0b30a4e32c40b187130a4e04040b185cd016626549f88c8f0cfe142c26c8a468cff) (q (ReplayFast.packedGroup 6 0xe0e37c86690166145430089468327035c0708cb11a5630e40f785f703263cd415486630585064e06b80e11c76038406b83731a560c140be87411d2e19ec35292d519620aa44f886631cc20e0c24d86590cba0be494f830f0642125c77084111ec614742398711252620bc0c98e9086e7035c0708c39196236a41b986391d2e39dc0f78e610a4a295c695463981ae03846d48c39052232c40f78d2b0cfe1dfa1b9c3730cd223e405986b10a2a0c14378863886e7035c070817d1b5230e465881ef060a0a441b983830cba4f4c17c437381ae038461c8305052205f465881ef05da34ac1b993830efd1ef633f833a8ec307bc285c2a91f05038606b80e10a161a9c2ad93ef0c0a198c73d87611879142e06b850b01c21fdc3de860518791ef614887bd0c0a156c35386630ec334bc732876119691ef66518d1b0f7a4f0a3fbc6051b591ef668d83151cf51d860f782a9093e1c8e34087612615142e06b86630d4e17a42ad80e10a161c8c5ea8c2d17ce309424e876794b61762391c0d70bd21a9c331876f0b6e4a6c3918c608a17198c7168c891c46341c285849f0e4b1a0415487608e03029c392450b98324c3c683443d8a2a05f41828413087a4b02070c51502fa035c33480b3060a038437c8741128e0e3c30086590cba4b5411582f9253e4e2c190831f092e007c06f84111ec611cc949859281c305f4182850b071e197411582f9253e0a1c07089b28dbb1c0c41545938c0a27da070c17d060a0e3c32e929f092e086c115851501c2129432c864f01ae17a406d870120f60694204809307fa27843fb86dd0ece30f43068c368a17145433480b3060a1ac437886d311621802070c0d726a617a433180d711621dbc6448c7b0b6e0df424040d781c21be406b866901660c1428588070b262094333889f1cfa399c3de89ee913f02cc28580d70c0a164a412c9f924fe1be45eb8cb7104a17b4166834d19160c3c332805c8b2739a42608e468a170384059889f0a16285c37c86690c0a164c3dec5e5139238422c9c6050d4a198c37c83050bba176441792b5148e14843de830f13de389c26c859314d927be35285dd105e14843de830f103a4ae437c858713de05a40479125256d291e690930f1861285e0be830501ae0e3c32e929f04360be418780e10cd21be428a89470bca142c352889f0cc61774417853b0c0a309c68a89ff83de0aa4122450b913e038406b80b3100e0c1421c833f222e198c2ed816b103a4ae42ec86f90ab6142c5238a17059a0d441468a5d093a3bdc9278169098230ac70381ef0a3627fa52ece2b1a1e127c52d4a17942e127426c8a71149e296e15486810e09285e71584cd14cd142e2ad86630bb2285c523851f18564a6c2db850a948f39746928e35148b0aa4340925e942f285c28f8a7109b238aa50bce5d098238d24f5c3050201227e07080d70166227c4f59381142e198c37c8305067e017418786050b264f8a4f5c0e1113e285c06b80b3060a05f41c7865d05f24a7c9c5801f06420c3c33486f90a2a251c2f2817d0cc6180496a8ee108223d8c28e805c913f035c4f5482599321334522480781c21be406b838f0c9e129c757830502fa145408047bd8a761c4468a4593859a0d320c9c559100d03860c980b301c2164c16480d708721ef444f8a4724fe296c41283050bba2b844178f0d1a61296e1648e0118fa19e4333805d062a33e2523ce151d3e39a465d849f0a3e199c927489f9cfe395493f8679194a199c02e83151a391ef66d886051b65164e05980e10592035c0c984390f7a227c33185930a42291c3028c270cf2017418a8be8948f164c2908663060a0a4430285dd103a20bc95c8f0d19fa31540f79243043634544f7c587270a14ea2c9c66313de304c6238593185527be33186070dce27bc5238cbf03de4c2c69c4a478cc6207495c8403245e4c1c71549ef990607bc9858d00913f02cc06b819301c20b2421c889f152e181465481ef26de297244fc9ef18691ef616483050cc6291c44f87bd0cc618146cc8679093e360402e8169061e182417c82fb099236d4328865b092e41d46bf4a479b0a36746d285931b710386059833f01c127be3318439195a07bc3038e0b1a4903864f780b30326035c21c80e102d2291c52d80b301ae10e455b86051ccd2ade2c386b50bbe2096333882494b702cc3028e7c948f39a473f85870d6a177c3338cba93df03840b480d7032610e44f78a5b148d2a5e3028c3094b7198c06b843914b6207495c85871c1a18147134a5b81ae198c21c85dd105e296c7868a5d8c0a348252dc5230c0a3962523c6630f7a207495c85871c1a361a4f7c66301c205a406b8193087227bc61583a7186927be33184390bb2207495a92b913de32b42c38ca093df07bc9858d250b0e34623dec6051b410386059833f0166064c06b80e10f7a49fc412866713de27e4302805d062a34c24fcc6790cf6344a4f7c6051b6120963028cb68f7b10e46d98cbb1882199c2ee87950f790386059882501ae064c4fc8a47060a146c21c80e1061e0be417d82a7043627bc18a8a030c0a2fa24f7ca030c0a2fea070c0d7032627e433189ef0326038402e86790cf62f92070c52101c127be4f78a4694af3c34961930a93df07bc182851b0872068c08b89ee948f291c52b860522b9295e3028c64948f285c9c0866300b9) (ReplayFast.packedGroup 6 0x246c62a49ff85060cd24f5c6a50d4e393a412c37d10491fae6d18c331a464e649e347e5860a1faa21ec2b10cba0c140be843d080d1c9633187250932176492492b513d61f94624443d887a0402258c8e9183e39346868d8f113e39442ad84b08e4b396c24d8724913f44547148c1f1c9a3434719849f113d073e88a8663195632f464f8c570932156c0e749f983de2bca4fbcd8d1c9e30746478d0b05224d9248ec55b0d4e198c64a8c5318de126c34092fb12391ef624387988f2714ac699459d990a31746278291093e1a042ce87930f791c8e2ad86a71b8233ac24f87228fd705f43f54761986632ac6918dd903de0aa41bd876093e302cc37d8519060a4e2c0d280171d5615524f7c30502ea35ca271c4e3103927ae33c867b1a2d26be28c830502fa4bd417c929f256614a42968ee092a31a144a8499f8dee146475d8541090615524a8c6f7129f172c20d48f98dee2132458c30502fa0be418f8321060a08ac059817d27164acc00f80df082214a47b1480781661bcc34184750652201a44fc55b0e4521de182832b02ea0be2391c6630e4520961bd8dbe8e4b198c69187252739201e0ba8305045602cc3e5c2ed0f331bcc3bfc5190aa91d7619182f70de60d3c13f8cfb07fe15522b1c329097514964268c0689eb12749b44499893a4d721d3c32908e90e3e379851905da113405188fd0a5e037a176c48b0906037a122c0b30de61464295901125e9035e29284f481670bb4059824501ae1d74746424581660bb4122930324a10bb61768bb3071e0914176877f0bd20e9c60c8be7185a19d424e9346874f17a435383a72726341a1c7cb1505db0e3c176824509ae323c3cc8d0b1c9e30743529392871f1264122838f054e1fdc2f486a70cc6158a3bfc7cb071d1cde3538c0e8ad74ef42ba450b8ad63f1a27ac49f0bbe4a3435a830f10ee13ca1d3c5e90d4e198c0f785d9256a1c0c3bf438f871e09145c484c5172d0e3e1828245071e1264265850b074e1484613866f0d52198c2fb84f48a17091424c838f060a0e9c29087f70cde17a4354866309eb07bc02e85d90bbe0c3c95a86b505f20ae40b4863d09e5126612280d7100d0e3e12284f5048a0e9c33786a505da198c182817d071e0be494f84990e6e132c26b87f71a06389c0f7855b0a151cde0be80b3067e086c39b4807899640a46424737861e145439b47f78996135c60a47378daa1a9433185dd0bb61cdc417869d0a3a41bc4cf89e08ec33dfc779472383de0aa4391458f9a724e4c65f43a7848a135c1768b92848b0bb406b80b3048a3a843028e9c848b035c17688e90ec2091461d8cb303de4dbc696424581ae0bb41228c490c0a3112122c2ed048a0a9c06b87610cc623a41d3856301ae181465e43a7854e198c4748563198109161d380d70ec2198c17688e9060a09142c787f71d0a14842ee881d105e4ae4706816905f234dc18787108fef035c3b086050b1f198c4748cc103de181c373930b1a7509163b0866311d20c140be851505f24a7c187821b0fee163c65e8d3703de09122c7c30502fa4a7c10d82f9061e14543b08663204e1774501902b105e18c41fe858f25891fde66089ff1a751f96660930f1a751f2e176865d071d1d862fb85e91889091628a817d0cf60aa4182824500ba086c28e9004874f035c17688e9074e3242258c1ef0cc64c3c154867b14ae1dd42ce851d093234ca1d3cc1f03de1e649b78d0c85db0bb405984b1074e1d7671b84c51cbd12c61d380b305da135c5c543a785da02cc06b8bbc85db12c418282ed0e8205f41d38f350cc61d746a887611cc2325c6888e530bd2156c3b3c2a9275d1d8617683a7060a1d040be84b1098a1d7679a866301ae02cc74a8e63196626bc696833f0ab61d9a258c30505da1d040be83a71e6a198c06b8e3b1c7a30647118e2d1a0e156c6a8849f0ec232221d3c4b109ae12c417683050e8205f40b4866301ae02cc88a9029067e0e9c61492f31a2d0e9e24d91150cc61d742ad83a71d091d762ec85df14b61ad42c38d2289630bb4182874102fa198c3cc84b1265a44f43cc84cb0cc630549798d0289630c143a0817d227a035c3ae8e2885db0bb406b84b10f961f948ba86a70bd2198c2ec84c5256a30949878d108fcb0bb406b84b125c21f2e06b8bb4896338ec71e8c191912388c3cc87f685db02cc19f84b109ae12c433180d705da445481385d9256a1c0c2608e6f185207bc3bfcef3095e0afa176c7e50962035c182817d20520bb4120cd37188a446415481ef0efe090415c42ed81ae12c481486630d4e156c2ec92b50e060bb40f78c29148a2faa176c0d702fa14542588f97261633fc4a8894f05da1f2c32e843d080d1f9625884d70962198c06b8d9b1b6e319c24d86a70bd2156c2ec8a5b19c91e662fb85e9183912c606b84b10fca1e623fbc1ef0ab616fc33992448fcb198c2658c851c4e30542df929a8f9705f428a82ed056227aa176c17d05d91e6633183051c52307c7268c910bee1a9c0f7875d052218e23aec16902fa0e9c71946399a1a1dfc9858241861e1dec17d816b04360902258cdab1b0d125e26f84c514d10e0e331924a86e71f2c258419383de064a161c7990edd064e154855b09361c8a070c75d0fc9035e07080d701662eba070c0d70cc6038461c85f7196207bc1b98d2b0552064c1c18f350585)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc95b4b4b844e02ca581c5ff05392b860f0821495bf03040168214873f118c1cf43ad81ee017c0e183ac95a311ec963442f861e10ba55bc0e900d91c1e2f88706952f048c7a64a7185560b92492c061124929b61df922294d34a2c4e54815902a1a3a533d08f0b46428221ec0ab087923e628b88f894c71bec47e4a5d8bfe41aa48cc5e91231026e072809a936f1bdc75d417b8a2a05ea4d0c5fd136d267e352899e90db199c65c48218d62208221fc667087d081e02d8206889f1a9c436444d8d0a2682034c44f0d9a1132001c0690006082a52cc299052e037a526c6f30a22293203cc04500f1295e193832501bd294e379832508e9293629585509493179c2f88e1a948f14843884a4584920d0c17d4a438142426a520c08b0122114a51ec08d0122101a493c305019a033c19a8926947703bc0584a178612204a4fbc313149127be0e18332936f15a40fb8506936706a40d2810727b51ef63de8dba935f00bc0bc934491e3085c47881a0933f1aac3538d76931f086c3cf498b811a023c94f49878d8a06a2116d2650459261696b81a49133024444c493183860be21c7c36d081105ee0bd838e923b09fc118491b8da64f940d2490780aa0ed2478d2f926fa08ec10848d983ae08ca458c1bb25ad20a60148828913f074c0d281a9011a208408393ab00a6002444cc363005d21de20e856706c60e7207fc0ff0279210e1438234904300b401486af25ae4bfc06d880785c200223f5d38f1cb6148c73c47798ef20ae23f2c66720d11f2e14482128f7b35e41888d3a8ec305dc20545258a4a1d823d9cb3916960c445af47678ece4f34591479785563c623c9c0c9018e0cca3a9c04f0ea51d9e18a83171675053e0a788988ec3351c18b8ce48ebb0c4c962878705cd1c968218c85099231aa391c0ab104d1c163338ade8c730c4c18a8cc88b870c44529418194b206022cec2b30e95163e02981308ac734f418b8cd88a4b0c541898cd489cf146492c44b18212042c32f443d8a361fea21cd00b1d5910d605081a4881f037c05089a4871f129c205438396221314587431f969e13145a84245965613145944241863e1eca010c0110042017c032839907e9035e2528418815b035c05985190df6153c4f785550906122c18280ad01661bec1918def071d02b62a0817d1162069432480a7088a02b2106c47307f1058e93d8821081e4a0a06bc0d7067e058c331820d0482091482d8c46848b198c353855b14ba18145ee8bed186a19d43b3424182c60912106c0d7067e058c0598245041a27dc26d8383048210d4639851d090e1532120d3cb067e090221ac91b18c90e0e21c858e841b058c10683830b7e136c3028c75136e33c21c1c605172509160598519060a1ac40be81a5048a111421b8a451ec6191c930420d816608340b1868b090e09140598519109a1b04243854d13de0c14796854101ba11c44d9927b1da606540b0c2d102c109062df8a46839f073c60184e71479073e26784d31475058e05986f30a3221342a78193039e14ac35381630482136c2628ced272631b2120c2410b86133c64289b71a0509063918c6a841b0904106855b1c4e134c531420d841a321468181ef1ee9090626284df14da290c52685bf136d083633984d3148207bc85141cf839e136c2628c02839f30542678c00832746cc6e484cf1c4d058e0b184db098a373a0b1ce21099e370a06bc33f0326083405983050d62035c0b186c10d7e09149308a570cba34ca0b1c0d70166146418286b10482121c4c781630cba192452284350da5058e0598163135d035e3ae855b11d2198c18281cf09621fac39282a7055234ec06b8d16839f23a43318c9f1956073c66082a701ad09160598519060a05f412288430cba291404889b301aa10f2122c0b3060a35cc2a642418efe02ca115c37b0901083605986f7060a1464358925903263aec4f7899f11e21f920c9c0b3032608343798c1f0a3230a42618524841b064c05987bd11b202cc37983050419064e19f8663060a064c1158cbd1a6e36dc98786e7048205f488a8606845702cc38284870b3a1bcc28c83050d6208ac32e82a70c921e4c0e786d30ec207bc22284990a9e06940d4851d02d2045c27990b5057908ae05986a70e0a121c4c784830916167437983050456091443b863905da1d840b48563093214741c147058f3202ca31cc2f92716285c94f459d860a32446c781ef052218e40be889e832702cc37983050f7a064c4c5820d9d763cb44f787cb0652408a0c9c0b30de61dbc2db87bd060a14643589259067e198c353855b0b3a064c106865d054e1e4c424891d093a153c2aa851d088a06940d48169022e13cc3cb87d106f61c14626868118d9064e3538663120e053c4988193130d16762ad86a701661dbc2db87bd067e198c4c2820d0cba0a9c3c988490b3a321a106c6830cd20c141228807041929763028c2094af02cc28c83050d6205f40b181a524c210dc7b14a4783de4efa46cc14f11b129160be8406942f007c770475d9a6e36dc75483150eb927c606480c706691d766228cbd1a6e4f1c6db4383870613ca1c7c0b30df60c14191834f0e8205f40ba899b0a321ac417b827f045e005c00f802d071e180436986410eb90e3e4cd86fb0a320bb447e9283071e21341cb48b182fa22c44f84a0389362e5248dccbf17b2) (ReplayFast.packedGroup 6 0x13c335836290ab014c099436386c631a205dc66b002e02ea422c66905ae3ca241ec5790cd220f45c484c5176920f633484c109962e423a8cb8b177a1d062628b988e6f165c2ca8fcc8dd7013c3a8460d93ee292a2f0c313062a333203cc0f700f116be50d84c3143910ae6878d5d062236421d9cd651a320c446ce435f96124d3c5ab42a1878a0ee4858420581ea04ee024807a8257005c0168396819b048c9659246804717ac39b401b803622d409d835f02563d1c354801b0cc2033c06185b70b7622fc2ee878308560814150813b084203341d9801b0d5219842ec92b50b7616dc2d7856510ae008a2d7c9bb12922a5c43940238d5219842ec92b509d2008c34385ac8767233c48282911079033618283b28047033c06680270046004c047808d124e0cd480e82ff0d9e0a9c95e8fa0840b02343068301192a194432d8741061e18144aa892b141e40cc10285ac885704ac1af88bf019e030c448829f08560874441442b8276100c048808f0c36476a1d9cf2d01650d7e095801b002600942db85c50b7622840fd85fb07663e841c489888257006c09585e10bfa04ec3548661019e030c045808f05461bac13186ff10e20c2c1ba88a1117e100c2f585db0d3610ac00980230266024431188a710aa22240919132825717841af85b70dd617f4045808f060e098c132812b10e2033c0668023004a4ca42d783e302960592095c307011a2914095483d8122022c491890b10b6100c04a90fc8bc320f444d413b8116008c009808d0276045c09988ad0a2a0694182830b1e8e211400d85e11e7a257c26289628bc3178448848458d561a9c4b6483d8b8a006a41bc5bf260517862628914827722fc045808d028e215409d85e1107920ce2f387818246491a375c833003504ee048808b011a04ec8af435f803620dc26f88a6866714640b740c18dd63c3200dc8c50036034401380c10036034401385b706661be43994333908a1a143c080d1019e033406180910116023c04685b70ede106c199853f0d821b0c362840905460d7a422c01b0b6e211406880270d8a1cca422c68501a2033c013808f004a023494f865b265241ea3c0c01b01a2009c462929712a20302306c301131514862ff925287af17cc77543378b6e0f2c1eb401b8036231209ed0d122a6063488e401b866e033c0668897111a04f442a801b12860cd446583151e8904f6797801b822e223444b801b019a034406180cf027a16dc44482a905761dd43b7878111964ab42cb85af11750d7e13180c3019e0a8c44b88cb1122148444143378b6e0cdc095835f10890cde00d80cd01a2030c06785b7027a023c0468c9506460cdc64b88bf1196183445d4c89831a434a4facf9b2251279664489e520be08e483149e5847608f4844452186260a4430291f113ea14844f24077819e033403b832c992f19447f34c95811e02346474c91811e023418182fa991f0c0417d4c89a0c2421c11f9090990f17ec67b42b3805a00ac1594c858bf60ed2623c565188d320e35385eb0bb931061858c4082df1ab40b74411882214a42024aa586062a941314c7f8bfe0a5c52c82ed082249ea63dc37d1231318677a8c6120ad1cae9f6872a98eb048c53c4c61878a411262bc0eb01d24032613c74f0b5915e62bc8b108f1f01543c783968af3315c08b8c6102be15e47698c2691e74e7c5d74579970a048c54144318bea10c4479857898e318ec15c4c6198c22e142578c7098e719ac33485d698e31b2435f86691f3e3e3c1f792db0aaa0d12637c66b008e08040eb81fd0d961b1c4e082c104c5310652c834e8ad717bc2b54bff886e03cc5ff45f78bee3102636c1c918d709b41054c6988760e62411c443104503fe0d980fe98cb15647ad44818bd21202631cadb024638f23a8c66b0ea131863358669173e316e2df8b9894d7137c5354c578cd228b45c284df173d31562578b8498a71b2435f848d0aa9314618892310676086c9744c4f8d4e156c21f4c4d8d56495a623c2850b6931161b784ff044531060f7856a85fb08a417e4c3f8d52176261ec5fd0a0d30e63ff8578926306f44984c3781d6466a61ac6cd0d9e0692619c02d004a007c00b8305121930c60ea881e98033004a104c2d8a2214640c14a3b8d9a1b441314043808628ea171c80706c60022070c49d0ab60df44e5840301c10ab618b82ad05c530ae24f8138876717ec1d94c278d961b240d1400588ca0012430c0e300d91bae3758860982f16fc2404c15a2b6063486d4c1383821064015814a981b30345de85b91785303e5de93911639205640a8624981b16fc2dd8bb89077011c27046ef807608fc377809a827b20ec06f4103820604f2604c1db103d301e18481a4980713a40c14c01a84e0a525ffc4690921067e0c3819e88bf0f849ee435986b2117c1d04bfb8cea19cc6764bf9818e036c2484ae388d22b8a172c2ad05c92fde0e081488b3b00b4015859c97eb011c10081fb0bfa0ed25f9c6f70aa92fbe2b285c70a0d0a160ee828526512fb605e804701924c42237c04502610da6237836901811e861b187a08597016402d82ca97d71444295840a8ad72fac316856a97d73e543474be988e2105a5f3c66120a92f7602a889897b310dc7594bd78dee106a5b5cb6b0c062db25eac5a30b2e48325e6c5e70be22dfa5afc30505f2192417d808f1392)) (q (ReplayFast.packedGroup 6 0x356099815e81a717d42ac8a68800b228c40d8005124a13144234005800a206c030805f02ca213a062c06100be007400881311e6d018e342835a800b053c39f88c71116224c06a80d3066a031415183b7062a0194031805f23ce47ec84e91d1051e0a4c00247218e4242522b0c0530ac129b63319120926f19cc33a893685430a8485d8a6d244d19c63388675166532ee1438cc885433dcc15090b6984b32ec15d86370c7a446a60cc56903aa141a3fbc7f7184a131460c4ce991e62c520c6d0e1031a44b265fc51109512286626902487a3228400b83d0989b31342df8fca989b37ac5b743d1a652037494b405983aa011c02c83d0836706cc8d44bf5810602248654bed86060bda5aec673197d22ee1488a7489cb17c4626449789ca125a25bc4b70972485a02cc0591fd50e96304891480b301641d28fea863f0c7c29c43a5808e0e9239ec6f311dd129e25384a5005d016602c81d5008e08042b28bf4874b075498a431f8a821bcc23a4275898a135c5cb405987de016207fc31f16b9016602c92db279233a2076cb0105222d7202cd2db00b203b48a892db1aa2484a076d3c900b203b430e91ec81db35448a140599aba0f8c96d83b7050a4f245f692e31fd605348dc859100b209d422d873d09720e949ad80ff226244d4076913881ff03fc8d6473d88b61cf43d884b9074909d689d921b097203fc23288ba81db03b413a4d5d97da056c8d34d5182b22fb2690c7d501ba3482085c10b1fc13526379854e9a8f3f8442a839c9a8b01341004d438d4a1aac6bc4d418bea1c12019c06d006600d485f4d3d8cce048c4724d39818e036c24a4d35a38243a411d91c89a634cfc7474d2b86460c0417b4d258d4a4dba691c54523750f461e8807a9a4303e424a4d1f99760aea68ecb2f166e135c5944c998d9a1b042aa4a5f9932297a68dc6f50646257a688c4b3096e452a170c1bd08e24b6401582e09a0f02ac2ff8fee9a0317c440e4cf794de16d2240c663090133c63308fba8b9317247d04cc78aca25b2625c08b04b924864d08920953f312c54f8123198d33be95588548f93038c3e44ced876e01b2675c6ab06221d32674c6190c36466a672c6650cce2c3a66fc5e71bf10c76072831c999b17bc2f38ccc99b741743a34cd9846a097266bc6751a0133367458e9d09ae390a664c6510c92195c32e88be9983043c0df453b862e14ea388c3170e2132fe33a866f1a31290e3f58e8885430f0c15048ad8612290a44fc6b1113d02b62b780ac87bb0f744564c378df63aea478d30d11e11046288841090c303a461b4033806621825ecc46917b10e7e259839e924f009c49349a78a2e269a528c6f314a1208e0798822997b40f42eb46298d5218a24d7c305135d32ee33292a499731a1483d489f8d7a227a424c5ed1091296e3338a5a996f14449a849278026249a426c517109905fe29a817e934f1bec4d341158a0a045265ac2c527ba11424c3c503130d06b602892cc820706b4081407982b601e2116c2f3018e0324458822d020e2242659c1bb1dc132c62819282995f32bc1e483c1077642b2657ccaf07aa0f348594cafa43a0f6c8554cad8a2e17ec243838908950a261448612995732a405940c18a460302654c5ff1391329e33085dc868318741a0476587f61d941fc47aba4d611b4063853e869b1bec28c83090f560d320b7c51702dd32962ff8cca994719ac7c54ca18aaa4b6c0af4c9d83de3e0264cc6050c123a8a52fcea70c063aa2209c5130bf6104c1c38452848f02549208246896b15b411a4181830212d46e28a5f09a2388a64bc053072d31a6159836a988b3d5c4154b3f8cea2b8e33093d0952b2bcc2608af49527199c2ed86070d321b9c638857494e70c4c29d422b8bd208aa528c6870a5e1162527ca4f14a22dea537c36b252d2956014802d2646321c1cb4a519e3a293c1bb8b68949f379478e4a4b8df6251a522c687083d287606d8f088097069402581a2941f1764319857293ef012c96449d786d60c6a4e5c63919b525263f58e988ec33a6c4a4452d8a5a1d824ddc66724ad26261be89ca89cb3ec44c484df09ca388a4c4cfb11312398a4c5c48724e526267d884d91c51125e24b8a7314ca13045374987837a1f4a24bc987092e297a4c3c4d7205d0d3637d8309069925b62fe839c92d31b9c2f9860692c717fc05947238d5219949a5460d8bfe1c8a2e1c60d0b860c5418b8a5092bf0c241a749558d86261a21bc4371d5600649534949952a2a4a4a0c0f104963be221dc43b1e4124ae0af82ce87a3032499440eb80720f4407549058922241424a85ff1275248e14293c904c918560e4803701d607d430a871e922b180c5e44911806e22d2130c45b07720982485c0f90faa1f042ff829e920b124428b8494919f3b2c4b486f51281232e2748222918b088c20c8513081508be11a89d7045d22fe0f1823491771cf43d883a4837f06fc0a54275836609d245ad2fd00d909d6043827526c122b601b80ea914f00b494b48a1a52e032c03d40eb81d601b244dc4711889225e2198ae291230c2c05081a891071a9c44147bd86262cfa2e1c60d0b862952306c60d149d054e83e8153227d149629287bc911b337c18b8d429113054c0aa91128ec314543b048838d521aac6b541ab8cd606aa439d0450b463f6242dc4b90af1215e025813286c7) (ReplayFast.packedGroup 6 0x20dc71c88b9183639246fb81eb27b221f4200800e906f16dc2e28687106e1594562c4a307c216aa31fc921132a135c262863f1582048c0f683808c7f1a9c73043818d163472007c00f0c7e0e024f3cb630b8a2b1424389e6958b0e0c2dd8921132a2d8c23b85b71a163074564860522822b12564cad5098a2b2260ecc1d0d4a1a9c4f584c51ce1307615486610c0e1e04373930b03d234543028e491bf2343c60e4d15984237f47258d0f9b0a21f2550caa1098a2a8a685cd0f0c0a342c2628d149a1f34642628d0e96c71a2c76089210b7e0cfc3308a6b0c0e1b9c6be8d089243171400d8921060e09d424686fb090a2d8c33585fd1b161ab449b92610975362e2e28b6304ea17f42438bcd1b162c6c3028b1e9b1729ac12285c50cc2181c26f86e725d617225b1c5c504ea121c490868b00362d8c6068d27890a123449b873c96c73f6c3458a6b1d8216fc5c58a8916c62cc2666c487199a279e37f89e6999b1a2c2df8ccd1b161a2c3308d270bb24ad46be8ec09a134c646844d279a4e135c6844d138ce619d46894d8b8d4e362a490c92109bd365e75883589243134c2e2868b05a2006c2db87410aca17f449083b525b604160b3810502c91d062df8741171534c693f8d309b23135c9b84c89a23e32248aa4d8f8d561a9c5a34d8da6064cba6c5ce4309ae3a2a09cc49d02711ece3b387b28bf34c2c37386610bf2181a535c6a514d52d8e1548780897f0c543a643cf8df61a1c7fe4337866e12fc85583cf216517162e28b62902719ac2fd816e8ea71b3c64c87531025362628e84770a99361e0f48d8586ea128a602c5e70be630126c0c441072135fe28585ac9afb2e2c54b8a889af70c2c6514d778f4e1162642c3871909337e2f88cde9ae7013402881a89ad7146437d92ae9acb17f449d4c438bce17cc6214d578bce17c470b4d538d4a1a9c75244df8b762e342628b9a89a7137c5c284d31455137e26284df1459302e2dd8b18959b16ec5c64a6b8d4e2f224f3c5bb14d62ec220ec6c3034905c626b817084eb09d420e44cb9aa6132c6ab43e387c601644f345f99816135c2fc4ac1959a2b02535c4d7171914a62948a6b1c49357628886d29a6334c473a40b1809602c46034d51809e06a26a2c00711e120de41b841d970a132c5c4438b883a0e2c0548fee9a67097c6a2826296c72d942628b629a5711ac5374d1f8de6310467bc8a90aa914a626984c514c1105629888a8882314a4202841114c610549534cd18bce2eea664c6a71775203628c86fb0cde20342aa830f08ee22ac14688149967145c2aa4c87861631fe055851b034922ae37d895e869b266c1a68c36901b22ac40641e383c608ca627c6631eb53106298854e831f063c27b44278d0e142c32f4425884e3104212842321fd310690084292201109e881920f084e480a03bc077126d2fae29884ba97bb22c496b85311fc52dc696b8c06881f14bc2988325081d20d61858834839b073412f4b6f856629ba5b6c6590cba33da534ca6916c52da63288d2a94d32dbc2628b6487ff30dc3cc853107fd29662959098835b19cc5714005800a06b2490c0051241295e0028cb2869b00141a64a55800a2952285c0050a1527660028bdc938f001463f49af800a31024d5c00519a12436002890c929b001452c4937800a295a492c005135d226600288988483001412042ed800a0bb2207c005081d12260028488918f001496048c1800a4d1245bc005190d0e36002838c8b4300142d048b3800a3b82457c0051ddd06be00281ae87ff00141ff40df800a037a454c005247500be002802e9147228c5b147c78f8e4b1a451cb690bde2d945928b6d1616126c3408c4e913b14ac5f580d70811224e5fc88fc911717fc94e48858676086c146886490ff08d4143847490a3147400f48358bfe02ac132481b9286206a412c47b241d206e3e380e08f8b024c0a3474f8bde1c12253c37d14d90d460798490868f0d1c3528b708693144c652434793b201845b38b6309822d920e9c3051411053e6e588251bcd01862888060818b186c19d40658a563b5a030c52b1a91017e00290091a6608a4253401f8d52493200ec2f30309004607c874e800b0044002801d059a22a200ec81b124a20d2008c01d00223cc200ec011106a3d4416a80119182221400888b300c2017c445815f0cea0aa408b88508023004400281d3124a0d241a3801d06a222bc28c8ca31f7d0046008801f018a2304032805f135625340a7888511160fdc24382a9113a17c43e248518b7e27f23e2c375110a045c68f88a286a3135c45140c585aa031441a401f8b6e018402f801f02be23044428117111624dc40b401f803e3d94002802185aa0d4200fc8c1003a228c26f88348023221444588c1029e0194030805f0cea0aa445b880f0eee1f141fa837500220e24451889d0be2347c4498117138d00464288675116e203c3bb8011003e22cc100930f10fe211c01048518cea22dc407877710a22a5c45148b780ca017c34785b707f10d4637d830906a122ae28e8c36800b0014454c8351146131c4544893824240b2427c60316350016002814e896f12dc8a74847861602ac2ff826685270c2c2fe84e6800b0074445800500c2017c168888505523d944a889b7116e23e40af8609113a045c46385f10a56491c35488aa803b018402f801d0022))) (q (q (ReplayFast.packedGroup 6 0x2b2a069c37d01a522ee45d8a7a931309d45da8b9f09822e424c2c14b02bd1f9e3478ae3101e1aa431986ab130a1f9c6aa89891a952b1e56d8ac709822b4a5f5c6f5064e2faa646ce3d06fa383a642c51b1a0d320e176927a98f7179c7ef4c7986e2114a36ed2b927510dde36e85d8841b08343b2414f86ee053a3afc6630ebd31de2018628982b30548934c5f8f9611d24fbc9f70aa93176101847498b70cb423a49ef87ee152c451488da4d227bc20544cb8996131426b8d608c7317d430345e18c7217844464c418cc6319260ec37d20362622555caab066914b629680de866b0bdc19a8c1b85ee06ec94f442b88560ecc2628524888311043004c1787d61552609d29908a5282606e92848ac7158c4e5c605221116562cb859523a51ef63578a088c7335bc6d683111a5d0ece1d989cb062e18e469f4563a11a393a1bcd37b06f2488c1e0922086f30f341dd922686ef0de41bb8e44885710ac3de856292932524726437786ee0dec709437986f20dec6fd4aa9a4522aa2521c6af1ab9261635486ab1ad125261be8e1a8fd74f9c73f471d8fd62524521851f1ce50b8e35d86af0d720024171871c92ef146c2218d391309234e2aa854f01f211b424848cd91a60f7c1e983d92159152e2a5897711992fee1ea8f9097ab27d47c883bf182a449c1df912891a7234c1ea83cd2175234e85883db2445073e0e788d2958b00ac1cb4ac188fa11e45bc4aa99b7e11ec6f04aa1926e12ea51fc0550729018e37c806291e32f548c548df81c6435a38ec4550b3d000e074826d052a1dc438e939b00050cde176860085430cdc150434b91e20d2a466c54b1199234e51f84d1185119c6236854e877309e410f83b9044918fe46f88d280ff03dc03f46318f4a4c72115c6630455149e2938dd31b9213046ef45278a4e41cc2618e608a4f411c71d44d38d5e145465141938be233f20b0c19302c22cd21c0c48724b505860b08aa103262aa433986711a061bfc26d8bfa82c32a841c086a70326134c00781610c62064c2f58cf5098a33ca0b0c6a70a4e2b0433081610bba2b8c3fe863f257d149e33586a70bfa0c2c19985e70a4d18fe3398bfb0c7e33d2550c00f03261a9c55086310bd23422550c00f09a6064c1c08d090d4e17a45718161182518c657186730c622a849ea87811a050586571868b02c22b149ea4c138ce619845fd822b1a052b1608b8cf08703064c1c049fd811e022c7aa4193958a2c6c15481930cea003c4fe8c0b951a048c5c74c018a3a15325fac6ab167d2b3e4e0826683272fd433a800f0d1e203c2698ac50eee2b3c345816103252fd65fa8ac5231d2fd65628b8e97cb1aac5714be38e0631ea5f0cdf31be92f4e4ca8b3e931717ec37f8389195a121c4c5836925ee0fd2554c00f15512f464e087f904cd2db6385841e96c7127c3a94ad78bce1772554c6a70bce2b8a0b0c51902c23b4c0d181470d8a21342a7855503822aa400a814a95ab0e344b64acfa6ee2c6a566c6a70bd22cfa564c5ef17752b162f386a7001e2cfa561c26524ea099a44ccf5f11321832560c5ed0bd62f8254ec0a101bd2276331889c9537199c64148e38de6310203bc32300ed017e471805e83a71ac40e9484b804a212a45bc9c3116d295637d877e803b06ec00e4a0f8a322fca4f3c6a71635227e35d889e9387159c6424921810a2fd2486c2ef197522be3318a0e913b17a460b484b802e295241bc0e9180120ce2388c128ea7199c99a47418d56212a346d325121918fe5f28479246917e656084d725dd17163278b6c8b77006405480531fdd15de3a589c2892f155424b455786560ca4457452796ba2b8a26fc16902fa4c9c5d344ab8a32285c0838c06801f003c12243838d4e2cd2007c00f0b7e2e2c262838287630c140d4438398b6003e2e285bb0706003c13a43838bce2f0437f8bcc801f003c2e283b10dfe0e0c28c86a90d4e363c5358ba902fa294444e43838762003c2db866107064a24154856505764c2c08b81e909463e8461e87528763003c2dd8bc10d4e2b3460582a90cea16dc330860703da1b9c08b84ab261649240f48557187a141c3a983b0854b1b04362825e84a7094c152440182ca04140df41eb8a4e2bca066c6751655003e1c1800f159a16ec5458bc116660aa43538832801f07ac2e286ff04ea003c3308bcd019a100430386e7261607a464c85c888031aa43538a6b00c22ea2066c5c503d61bfc5e686610b6e29e45948b350d4e35c406642478df615520f5c5bf17162eec5448b3119a2048c04ac6a703d9006e37d884c801f17146668095001e2a6c2628a9c801f025400785bb003632342628c9a80372c6c353801b0b8a279c49089950cc2349c3a081eb03d210042628c7717a2091c62e440198f2317c5e982478522091a04ac5bb012a100456184c5159d10062e289e7001e02545508921132a19843a0806103d607a498586e70c0e1aa43538ad6812b137c2e289e7001e24844ca84770e8201840f581e9012a1aa4353913d098a396204ac6610bb2177c69e92b50d424c2c04a41eb8aca1a1c2db8ac4812b2cd45f18cf31a0a02542018cd2819b34f46c380cc801f003c08cc5771629003e49089e70c7e04640078a8082331a9c9b88e3a801f171423b85bb16520aa434685bf132a0edc33085dd0bbe07b42fc87830d4200fc08c81e90596) (ReplayFast.packedGroup 6 0xf167c8818d078a27d248dc53126391e963d284588f2f199c3cb48a985222bea44ec4730aa1224e3ea88649107288c1488a26831b06348b048498f96408a40bcc15077627d240ac5fd158520364d0802f03f222da2b4c5fd0ad207dc1ce47f78cd21ab437885208873403c21c423d847a4762080c82102011fb628d85fb12351f9e2f985e715fd1f3e332866719151f260918b908ea7307c0918a9889ab130426a8b648cef19dc33c8b9a8e5b304c247470d963607bc57f470194520df451540d38cc6034a337c309023118d61628cb508a515ce2ac86630ae631943f68635224519b670f837d1ca105c60b88be08c5f181458d45f7811e022c1314509845230ca034c50900d115ae0478c4a872f01241cb452b80ee0582267c8a3099e136c5c242dd81560c2c28d8e5705ba0692053c51b014e41c2241c179253d106618589b280ef16fc03b440fa52e1e342398a6285bb041c2c742a18c5600120b1d2670b1e3fba08cc1290e0101de13a84190232058c058841913361a2c2b780ad081e14ac2978531048a028c03b80df157e173c00d872d11460b744e0844508920a82207c99b0df6298c4d384831541058e20c899b0df6046428d840f015617fc6038c37037a15ac4d28163154a0a5c176456b8a3602ac60381bd0bfe266c4e3850310ca22ac1438c82881f046420c856f14aa121c45184db081e17dc61085ef1019103e2f7880d1925046603281e9081e15ac08c440f8c5e10642b784cb0163103c14b80b08c5f01940f4862f0cda1c342f792450cde335a386c5f516ba4912336c62d0c764dfa317c06503d217bc62c92450ab62c6a315c02d215d103e4cd8c371156018468d840e8a5b4f0498b8a7089c709644d944df837a224a265c1fd00c912fe90c85a323a912ee2ac8752883316fc20c84bb097e2b342f486a70f922ca225fc419159a29e225dc4190bd21a9c40a441996362cd433a8c0b102d1046015818287ff0df45c743e380ca05821c5c5ef0be231f2193c6b70d761ab435785370aaa121c3178009090a4c82192c6a5097d08b635484e2824f00641c540cd87de0f8a058c99b07fd0076116801c80cb03340c9889d001e12ec19180651fb61f9a032c89d0976064c007812701620c9c192832300ca3f6c26540658a2a266c0328a4d0a56193c45484050a5a104420c8bff053200b466c44bb83263f6c058889d001e049c37a84750cda18ac25d888315c512ee44e800f024e02c437a862b0976147423a86870cda1944386868f101e1f3c5ce8acb0c06137c5be462b8dea11d432784bb0a2a14d42998a3d135d02c60c9889d001e049c3fb86010e5a0c8c058862b14a502c644e8193001e049c3fb86010e5a0c8c193824501621e62396c3090dea257c23a940b03a21904199872c816303cc75580b1002a22c23fbc193113a003c09386f50c022654320806504e918ae08c82c914b22da44248a0c824f064c093862a8997132c3fb462b9fb618ac59a86a70fef0334571462b9fb619d4347880f0cc218ac50643018bde2a4a093c127113a064c7ed87f70602363c3308b3f0bb22cd45938be316511fde7ed8b31060219d45f28b4286032a6c1918c950dea12ec5f5852f1299049e1808127023217dc3fb41278602064c09382c9157217dc5b4caeb17ea2ba255cc1930592049c5838bf51609296615482ab1641049e093889c8603064c1808d8c94a70b245294301832622741648a53024f0c041918a59024e2a6ca058183005200540158e6b0d192a6e19183010dea0d3a529cb430d56344c571489d801e2a6c5298b8317262f241be889c9537294c0c98bbe8a5b266c28c84110a59294e0c98fdb17cd28366c88bb280eb123403a80fa933f0acc1b8499586121ef2269c30b09a521de43b84c519bd234e0948d508ce319c42aa48ad8d4a1a9c73848778bce17c470141678266059a058c519061202c2408c4b11a8d1cae43b8008848b14642558b708327091413a81930cd6146439585fd02c224ec4568c3714aa194c236896d187a0fac248472b8326003c39581611022234c4418bd29023003c39586750d1e2044330899517ce3332395c193001e05843958a5300c2267c5e948d3941a234a529c0b30a320c240be8c3500963aac52a4a0d9336146468d8d1f14a609fc5b448d38a321bec4698d1a8e570c243358d6b1486194c43b839d0012227c9738f208327003c39581930706283457186731a0528361c1819314f2003c3e48815a7aa2b8a3e4c12319e1064e2f381928e57058400786610cea1a3c40788110e561f2466f85d91e961a9c89e89eb14b235623e4c00f0cea1a3c40787770f922a5c54d87c9001e19d4347880f0eee2a5c4088661271a2a32395c00f0cea1a3c40781610cc21cac66f8f4b15c61a9c4f58c2b1ab21bd419188150602283254dc5e70be22ae2395c00f0cea1a3c40784d70e551f2658d85e7001e19d44f38ae286e7048c1b98a9689971aac265472b962a2de454d8bb288bb1cac3e4427b84f61172668c6d104cd333661f8bac94871bec5214cbb8faa14143064ac98bce2b22656cbcf03c1108e214842321cd109e3568426993721a478c4253809a094a615ce3b08f637e2565cb85171e2dcc6158b86957f1bd419288ee957b2b2c55e849f157d033633980cc973b2e3c2628b9c940712745014adba5a6383a565c49d0936)) (q (ReplayFast.packedGroup 6 0x3afc3f786e7057218dc549421188b60982107c291161107fe0ff852b05a222a414e919483ff0a7407681fd181e0b448e141f78c6e0b0a0dcc6130d0e27320d8cd232379068630486051781067e022815b026106260648c2682ef0bcc42141739ea60a8209fd3ed0fe104763318eb8822b1bc4341931d0f7211d2083cf3b1e721b4a05cc6690de232aa04cd2dd105212a202dc311110900f62b489a10b9a4c8a01dca81161e0474515401191660c7a005c3db08fd001e3298a5d01a217f40038c3d076a0e24005936d0886270410b82790c4605ca005c6bd002201ec10280c90016098a008c6af0ca6192c356817300220ff4951843305b609e41e185ab1fa1004600492e31a89001e35d86af0d62034421085fd046e0044820800703ee09242c2824f10861fec22a822107fa4a8c14582db26b2087c0cf82170342119401e8d4d0639001e35880112082034435e86570ca6192c32a84210bfa08dc2718389070e2f440cf81ff041e016c04c82670342001c01d84330e1209e40d8827a8133110c12582790c3a085a008c65314ba1af406885fd0022099476a813f0ff20272008c6bd0d761abc329864b01a217f42c28a41022a026413187fb08aa4a8c23480f90516089406f8011033e0844141820f0b6a06242d182df0f5d026606885fd020e4db47c380b900b2026205cc6af0d76161422592a30ca6192c35685b5017202644e085cd109a158c52f84d70b2504562fe86bb0b0a1abc06d81150056088c083844a822b17f435d85851482194c06886bd0d5a293408a936d020e05dc1a781c31542154437f8d470ac602e477e859282ef1ab404e89c10dfe17340b08a5e822b161435d85fd08aa041e145809c81a319ac18580ab01a2395c63f8107022a32a429084d30fda22c441080d901b60b8c11a8892822b395c1858c7f020e023406880ab0316108411b856f022a05dc41a886503f207dc52689ab11324f844eb835313860e1c2098011051610f495185b527b605840a681b91a420edc2e682d11786299c46f837f0e6a43fa0dcc0d10d6e05dc432883513ae0c2c63f808d27c207e472b810703ee22640088115135629341c3843d0156104c95185b513860e0414985d482ef045435b8e57061631fc083808d015619ac0bb8a4d070e104c21e837105ea477c08941779cae0c2c63f8107011a0344423817721b226ac4b68387005e08a40dc4177908e09fc1858c7f022a1adc068866b02fa32ec45f41159cae0c2c63f8107011a0344335864f0ca2193452e811502ee211c45b896d04fe1a441c48387005e08a415982dd1962175421388cf02c21494168919e85bb146c30681af08090ace08a830b18fe023472b81070c9a29740bb896d070e00bc114884701a206e69f092d682ef045472b830b18fe041c04680ab149a0e1c209843d02ee477c96b41779cae0c2c63f8107011a29344e186910156104c0fb81150c9a2974328864f01a219ac113817505da029c37e84270ba904563268a5d0ca2395c1858c7f020e023406880ab106a21940fb8a4d27c2226420987d513664b5a068c1770616395c63f810727b605dc0688e57061631fc0838a4d101a16147af828b087a11a4055851b0bfa19ac08a82cd0b9a49e437c82dd06950456055817701a2395c1858c7f020e293420981f903ee20342c2843d022a3d7c14584690afa146c33585fd068a1bfc1598297129a06e40b2809d12150ace72b830b18fe041c28d888b10ca19bc344865f05ea0aca1a2c43d061631fc72b81071ebe11a416e88650cde35ac1a2466f8d62477c96c42dd85322a844824177901a034428d866b01560c2c2fe8835108e395c63f810705ba19bc4d5839d07120e1c5e8889f005e35ac3e0822902ee4b5c4bb91df104d05de0bb800c85bb395c1858c7f020e02ac28d85fd05ba058c2b4817d1029203640680d18122030c068899b158d20364e1830b101a395c0838c7e958f183421e83890929122633386ab0be2340430387850911221672b811727821dd43bb87850f2a22143cf452d8cca3092244c6e70a59029e2ff8489014e2262562c4890c192afe24f8a5a95731a949b546b9975e2e642608b8a89c719ac1ce86b90cbd04067f88d7309c6040410044e389c607f2472c8e5154d22862eb88a08d171ab41b542d38d1601dc1694aa583fa303c7de4aa18032027435686b1138201ec06580f725ca0b8a54ccb4517e126f634289bc85db089c11490d905da226253cc607267a2b8a538d21f2781298e2b285c70d0a16b405e80dd252e4442529c6671e951ede4f887b6915322a45ab4a4d83f207dc01745f98bf22b1a17fc8c705fd285656d8dfa8f7709b450a446f83520694083846e829305249fe80c70f75033606688708b431b14360829d27c216841324a3d8b8e30f23f5c0b304611c7638e80770fd634c4734454b919a1f642a548d9816623621bbc5ef06ed28a60f48740944f2dbc94b49958cd62652472c1231a1910a633388e484c310a4931826094470bc40894889979e076a3f5cd310fd505464448a2302a241b2511c88920cd0dae1b58d76899b131c2668b88896f344425b489d94de34ac44e4a0d95ea0a445a849d781ba4eea4e3c0151589105e1b8841693670a0c5f647cf8cc61f3a4d7c0f70aa9269e4668caf0d2a275a4cac5fb247d257e141902292371bc4341891b18b5) (q (ReplayFast.packedGroup 6 0x21fc8b5405f81ae1bc400480ab0cd202040428089010e017c9f5916b1ede3dc4127817f071222e430189a313e6194c6a7417f810219a400480d70de2017c05580850112021c7ed858713be18a4502405f81420294185851502fe074c02f82510a660bec19480de8b0f02ac33180850112021c7ed93eb1ee2207482792b9137e273c4f142e1955a24a206bc0ab01ae0b841c7ca010b0e26a2170c0d70156140c143c59705c1035e00480ab0a2a140c1c78515014a02ac0428089010e1664321866f0d0245f48b69179050e338c44680db01ad1a06042808708f626a44ad8d5f0dd220c453989968cdf02ac337847b13520c4c4ad466f861619a4042808722da094412587bd22e2186c8b9869722fd0e3e5ec8a1d071d190e042808712e6255c2f887051205166602f851d0b32260430289828b3316644d485f1142624a46a786a70cce1cea2ccc2e11a9e18143da90bd12950f0e1e185970b0f0214044808313d2275466e8add0b0d002600486f10156021404480870a060f0c174859713d2284c2f886288b2f02240418cdd0c0a1ed495c897e85d30f0c0be82e88a0727cc3028a0085d302140448083010e33743da878505d225ac4c08d5f14250ba6044808319ba1ed432187850be2021404386050bc60ba44b743c393520b8630289a28013066c1858669001209f612186d2832f065c004830b0cdd08d687785a3221506768ef927125ad00260448083010e1ac4357827d00123c0c1e18f0e801309f441086af0d6202aca0f8177046a002406e859e832f1bdc0448083010e065c13e93b91e063fb43ab82e111f9065e32a82430df21a044a888b90a321bdc0448083010e139c1828a0f090a153c0ce8197033206f4767868f07e20f9c3b785410a0643dc8208598833b146437b854f060a25442cb819d00863aac00a870b0d1f057c0a8868f1449165e45c80850106021c86184ef2182168c2cb90c907ca433a37cc6f7109a1a0634088868d7b281c3028a048d0319bc18289b70a3a1a0435e895d12b2130c4b046bd8d7a25e44b884c312e91af604180870d191a060428089010e235c47088e711aa234455686810f161d7435a88fb139e018447546bb91a219ec3ae468f8106021c4208839107e1a3655686898f1219f60b58356878749c41e14187830e09f2337c24309cd19864e787cd17e1195e0428089139e48bc4d6465580c6230a2ccc0890106166487646538d423d0a327c2430f79158e2b18b1485db0bb458a464b81561cb47af463f81f2123c2ff872c88231a3420882fa8c6f4ffc13342fd805e231c17e460da48e0aac5a445eb8a1202ca2e2cc7b1492034455945b99e523cac369459380c60b52268c37d1f4511be23787a2899b184c06e8ade898f2fdc2a7436b8cd21ab4341836a88df11cc3d385cb0e650b36237812e82431aa45b1406380c60b34213812109a2131c0d484cd12a213665c68603171d128633e8681166511be2c5846e8243018c1668427170a13640908b8511f2164a090c06316220b342138b8516562dd40908b990be212845d0893d09b9136626c8b968243018c5ba8b8516220b3421386f902422e6c342841b0b961372090c1210b7215643048c1d09b22e845018061172d164e03182cd084e137626e81a889431a94250457d97f630522b3c70f25be233226dcff127b5131623b863f03510c762f781ec80c71cfc031831d00c61cfc9d043e388fa06a213ace6d1c96130c6f6421f8cce4b420d6c1ad04ea136c1f181e910ee003c33085dd101e1a3c10f93d484eb09d435486a7115a01842b341ad898a09d42be84db10ee06b22bec9eb00c244f226dc4db098a2e3c26d85e70d4e06b226dc00f09b6389c35385e7167e340a26dc27509b62d9400d81608acf39642628e308ac74f045a045578f464c722a8c55717d914ae2408b8e8a4b181c3af86e718e1141e2c48b4089c7202439044d78d0a253a251c00f0d1d11fe3538ad6823f199c4dd87410c0e0a340f486e9131e097a01dc03b023e048453b443582a6109e5158427146e1314516442788fe10d45188701084e120451a44278b6e1dbc51c842709461012213c685084d11fe21a8a3108fe14ac51b44a38b6e2f5a22dc5191af510d65168435146e13145154435886a28e449e845a88ff101447c845b835228b42618a2a886b10145168a2b098606a44a884278c1228ca209c4c3035110165178a2b098228b21c0c64707010f0e357866e819b03342e443bf861610d21dac06117b90e262b28a3c870f06ec51143818caa17121bfc5eb0ed10d5e2f98c22839f0edc0e74347859a0d320d4ca69114606a45b5421f8cc229e20d4c5c70d0a087c5f785fb16c2159461e8aef0d9e1b342518375180a2c941a38b0b0cce2f5c5b3847b03da21e443e8117012606a453e421f8b8e298c4e1821f25b9001e35b800686a70abc699434b9a523a4c18a8da6868b19ac7c6431f8be610e218ec1a11229038e30f9246812f3bd482283bf207500ce071809700650bb60f68d2c85bb11cc91642db8a2e3292161c28525c6097a15fc02500263ddc0fd42b3953e0afa150c6ad083e330432f4293920e141a13dc5670739098e1908a1084c306341e68c1484932c1457481ef166102a61818267054a02a4114802e844b14141ab42218cd6359210fc5fd1e022fbc8888055285506b600781ac842f) (ReplayFast.packedGroup 6 0x13e44e8405fa572017c302811d1409017e3eb86e92572230c37b8009030e195404280870c0a26046af896b060626544d1805f137d035e004860510e900f604080090caa035c42f887b10d600f442e40d781020214044808301ae27a4093c18f093e275206bc081010a022406b8a0b0e8a4ae467389171362048c8ac893e81af020432a80850112020c481897b19ce1f5c36c80a68103020406b892901ae01840b58b1481af1954042808302fe035c093897517e2048c66d412782fe090c46181910de2035c0938669010a022450587470d3e4ad43cd8a97067a0c3c93b895d199613f427d915e8323035c0bf808114161d1c95a8a971389035e040819101ae28044e284c113a9035e093808112de0c0c4618009030e035a0c8c061128a24cc260893882ff0024429412781020024093887b00c221bc431800902ef1304433412782ee0214041817f00c22c540938b8882ff02040428083138a05fc3c5869f17e224a20bfc08105c105de50587450f0a2ab40b5c90f0982244a093ca991559044e3318638814f2fc44ba40818c0a19540408009010a020c043887512d626046af878b0d3e064458d4081918600240c383030102029c30289f301af14441219258814f181443a89a3141620b46a740818caa020430289808103230c2898009030e0c0c2ff92590102181443a89f314161b6434f87e30f360d042a340818a26230c0048187060617fc92c860513e6148c4e8405f8cca3402004c8c30caa065c004403d862a02140448ce7278a291a004c03d001202ca01ec03d00be00240448083010e0cbc053808111aa25bc496831523c6441c14891ef04fe0a6a040c00900be029c0428083010e020447d895306221a2417240a7810a255c4c1897d125e1c9c37488310a7625e201ec085007a147405380d712ae24bc39387870e21035e004803d0a3a029c06b8127111d035e04280870d762352053c00900be044a01ec05f0012044c04380d7007a017c0408957065e24b418a91e48103002402f803d010e029c042816b0cf21d74040416b92f2017c004803d014e049e189817e814f021404388d711aa1aec47d403d80be002401e80a7024e23b429188e6824f002402f803d014e049c5a0852312c1049e004805f007a029c042808705ce1e2434e816b0dd21a94093817682ff021404382e70f1205ac041835682ef020c04383571301049e04480870bda178c3138606814f02140418087130623ec093896e807b017c004803d1192148c05341278d120b9a089c083010e260c47d896f0d1a24a206bc0d700be00243348083277213bc936819d0a0a078c34283691172044c11a812721d6168c88241278db6260c4b7831112a5044e00487eb0466079406488d900be0224043902108760e7435e904f03a5035e004811309de017c04280830fd6236411980c901ba00b40f28cb911720da409380d702ee168c21b90c082ef2474277808501ae168c8b2861d22c5035e11981e5040602140448083010e43248bb902108761b6c1ce80d6824f459c2d1917a822702140439156814f0214041808712fa28045a088ed0d12357a02fc009010a021c34186f100be31748ab4081920617cc382405f80be261c98e405f80121bc434180850112021c02f8c5d22d5017e004805f0de21ab43348199033609f202fc6f10d060224041808718ba43da004c0a7263a05dc00481271242020c044808721ee020402f91070f26295a02fc089024e020c004805f0102029c089910c82ef017c0408009024e24840448083010e43dc06e80db1acd049e09380a701024c7419780830012021c053931d21f2020402f811321e5049e053808100be4c740938ce3033a029c98e808100be00240428083219a044c86341278102017c8ef41138db600f4500851f13d1029e02f80a703860a1a053c05f010200243e992810cd202240418f0f12424b5c08985010052197c29c80830112021c87b80dd08e612d410988b8810305fc0408175190d02060bf8c8702fe02e404082f313fe2192040c50902f2002402f817f017205dc068851b12c602040648b4b106a276410081270c9502060bc800900be05fc3348cab01023d7c44c805312a902060408179014e02e435881770a3619a465584330c7e219417a92a3190a0dc434286910d2622e410c88f082ef03444b180810112020c043843d104e43dc49083750452089c0ba8177158a441c29e910d0db6284c4c88a070bce35b42ad85c1073505fe0048083011205fc04390f7045224840bb805f049e0a1e8118536849f05fc04480830012021c87b8229124205dc93b910700be0e3c143897d062a25120bfc05f27d605fa109c805042643b20bfc3c30a05017e004830b0a2a4c0402f87f701a205fc02f80d10c0a074e0428087140a25ac3a78b1a82ff022404380d7940e413c509405f861619a402f86f10c9d017e28a80090616069432182e9010a021c4ce8a0116822e242f886a51abe19943b6403d92f22754189896080130c2c33480d70de2193c02f80ab00120214043817f007a26644b28d41122d00f604280890d5200f44e7417f810a021c4c9895d1a82243a01ec6630d6a00f49db8908807b1f5c37486b50cc62ab49db895a8013017c04280890012259c4ef891f155a1e2c35a89cf1371002602f80d7001202ac01e86f10d060214044808727d6))))) (q (q (q (ReplayFast.packedGroup 6 0x59c2e7859103fa08dc00986cb0d7e1b1c03b8f2505a20b5419c814d069e000c1618f1e80ef19a433581671fe2004c36586bf040a0b5c03b8143069d01de33586691e9e12bc0aa8a6500ee2982102c16702be06563358ff100261b2c35f866905a206fc1a74103812e0edc0b3866b0cd23b9c7718ef506aa3fc42e7859102063b140ca8ec30af212cc3858ef0832b19ac0ab84da820719ac7f881fd00261b2c36384b90af20e8c76187ad09b6207c7f09295029a18dc08181951d91025e0d48c73012e19ac235862b252d059e0b3901703130154009866b0d961b1c0fe862b10320e64221863682cf07a433586450c8219a476f8167204a175c2e783e50b2240642da80131ff203a436486cb0d7e1b1c0c485b908ca0554405416780263fe430f86690cd63b0475b816683832ef45c8837d1701059e334800f00f74dbc59b40138382004c0d4866b0cd2059c2e987611dea03d4102807b2076006418d83bb2089059e0b382768503132c60742778382004c33586450c8219a42d6933904ee313477a427781ea01ec00c83d083830a0400981c118e606a422f82768383004c14082c50d921b1c14f81c10c690a7e0b3801300ce06a4335839111990a5e2eb90568503004c639801303520a041e490448503004c1ef81a884ef0f7c1ea903a807300e401b8fac812f025c14082771dcd0a061de83cb1dc50706375844a82cf004c639408f8cd619a4626401382ce004c047802501162774793418980a206aa0b3c18905020704364866902ce0fc4123898882cf190435f866902ce11d4141c1ad178e18145e5428185060a04334866b0d961b1c0ff81c512450a0e320864527c207040c4866b0cd2173c2da83e905a200320c4c18903833e2433482d483770b547d44189831206ec0e0424f8b6230320e0c1c1049e06b41a1829703120a0c99c8612850706b40c490450c8a190433485b11fb2168c5e1424f831207463358669267230320e0c1ad050506ee07a80f907f106260d683710d9219ac32486cb0d7e19a463d834903120a5c0e880df0376091c2a783e7038224c40af81171f3e3b049048b4883a319041d582dd068106ee1b8834903120a5c0e881bb0cd619a476081d103120a5c06f8c7b0c8a190432486cb0b5a0a1460d8b49107a48220ddc0df0d9219143208647049e16b414f81c3037641642058356853f19a432486cb20620a1460d8ff5053e0b7c7bc81bd20b21b6c5e5429f9af218146ba424f8c821afc12741d18c821afc1278340831319ac32286410cd2502c0e8829f0686062460643498cd619a406380cb05320d246078f7c86e30a0c62983698cd22622141c9d727c2191432086bf01be0a0c0c4847506810d5e33586690e3907de3d881f6869319ac7a9894d03f90d0e335866915490d063348a5e8467146411943258c2e4d8a190c47f1635049e35881270165094e33f83d684671ac4119419d8cce0c92003c0070df6134c22d88ab04a60672072c0e5047e0a52188cb8f06220c4e0d68bc68623250c2f781ad263e1bc4334866306221dec37392b50d32181c45786a90c661aac1be81910aea1c345a3834916fd0c4658d831102462a32188cb1b1e9a2cd2174cb150f3e2d02173c4f509e50b960d68b1c85c706b41718683178d0b8e34186870c062f0a170c60316690a6e0d68b9082e305c450a42878d5a32b462f427f958206a213ec5f115a100ee01d840484c727041608a3a82cf0d0c2004105820a059a12dc74b18f1088e356899f0445093e49b8474848b4c2c2c48cc4846b12dc11a8b9a84872c3c2608b10846b165425f4233860a4962115c5c70d0a2f5a10cc6ad09c1001e28b80070441084e3c982e2840f19ac40840098012081a101c0090b1907de004873083cb002437641e38012166a0aecf3702ba28da0e9c52f002106762fe80070e55064636a8190833706ec0de9276833314c42a6419782d62e542618b8683232e1c0b585c104562ea20c7c06304b5061e35981f682ff0aac64d416b835a2eb40b58baa82ef17ac492416b962606a4378876f127a135c2db8b87174a2cb45d385ef0552327457b816b01a61e045bb87f7150905ae3538ba8824f0c14273411d847608fc8df40d9876e22d206bc3c10351029e1dd81a8811330f456a85d4810f141c58a40858f922c72041c30901b20c840ba8263034606945af8efb191d02060c28183002a104202fc5190df6301c26f8244807b02ac50b4009801200f425180090cea19cc49c403d901e22f435385e7194e002600486551129002600488810106021c01e867d0e9100f6505817e8013020400480850112020c01e891710b2243c24e818e807b017c01e8081014e26c45c486570f9a282a053c08501062fc40538747127e4ad454b40a7810a0224041866080bf00f4004886f02ee218a01ec085011200f43a38745256a4ae402f8081001221ac48b89b102463d3449f403d810200240428083014e00f4435891717e226c2053c0090caa0214041885f014e240a01ec00910a60214044803d00bf273c27b849f135900f645287d70dd24ae4354803d0486230c33480850106021c3328bf111fe48c4480830302de3404484403d810200240428089010600f44f4812710f500f601e805f01ae02045c489db010a022404189cf0fae1b645f88b1480bf02044f6808100be1814042808913c6) (ReplayFast.packedGroup 6 0x199c0098033033a0f5c2f283250be207a45f7808f01a22dda047c609185d01b62de81a8809f19ec15486a50bea294c18b81130f060b1c37486050e520ab2020c479035100ce596804f032e2c4c0ce8033008201b437b8baa80db004c03685ef174901b62268ba70c12065a02cc37b035100ce0198160809f00cc5a94041974600cc0208b4f0982364a020ca85165a004c58980410eee2a5c333847f1c6101063ca87dd067a0c3c18a8bad02d649dc23e816c8073000c16d403380c6004e0d68baa80171ddc3ca80c48007000c00986c90d960b3400586bf0cd2125a009c00300661b2435f815b0072002e005801300061b2433586cb0d7e19a436383f107ce4ce460690451eb2216c083400b8026000c36486bf00160fc401cc55506d1002e00181490026000c33586450c8219a40ac902506d2303499b800a806b05640a440138006004c36586c700722b3c01a403998de000a01ac08f1ef900ce1b4800b000619ac32286410cd200cc1f883e7204a093c001803307e240941f6901700b203f47d440338cd619a44504031879a06a2005c6c90d7e1552001c0390006004c33586690082164400580331db23f747e08c5704e64c4c38c8031076e37ac2eb90148063004c33587e900da01c47d28031006a05347f881311e4900ce334800b0082164401c8003002619ac36586c7013607f47f882371a66005c0e3803318ae18747e9826d18d64e6c98987710e320a5419c804f076e37ac14b404f80da01c401a814d02622112019c003026d002e00593f70006075c40c805500a200c433581fd046e013c09b86c70d92115433586690c3a3c4481b8f33149e0edc0198085835a0212027c013201a3b647828fff027e03aa005c0410b2200e400180130cd6191432086cb0cd21b1c04d900d1db23e947e08037039203942d880bb202a08dc1338c4d1bd60f7430a83a90e3216fc2b8931317222e7c7ff820b009e02fc1cc84210982002a04dc003026e00e4001809b0c3a3f4a04dc0410cd2040c01b8591000619ac636875926264dcc38c8ab7076e37ac0b385d720ae026c07586eb2075040e001861d1f6d039602085910cd619a42eb83b701ca00e400180130c3a3b647d28fc118ae1fa438c93130f85023e3358669011d039601c800300263bb47e98103201902ee02085910072000c009866b0cd203946f580bb0c463bb47e981039f6e315c4888c6c817719a433580131f4a303c2df80ba81cb06b41a140418006004c3358669008100e600180130cd619a401c80418b9e30340a190148073073c0018137008205540b38039039e000c072810282cf000c3358669076e175c63040e58cd219ac0ff833903fa164430e903f1f6e09c401b8ab70e321c7c984877306b2039482583631e21040e0aa81cf0b22000c30e8103207d05560e780410006169c0a1c61d20ad00e60e78003007204de30e8eec8073073c00180390c3a40fa01cc1cf0b22000c33586450c8219a42d585d7076e00e4081861d039d040e0098c570cd240dc232880b029a0b5480f403980261b2c363803904ce0d8c30e8fb7209600dc6cb8ab6811f06b460740418026186c0018619201900e602a81aa800700e402080030026023c7d28fff01fb15c405dc66b0cd21d42047c61b007101de2579208808300e402083e10b6e0742020c08f007306540aa8003008201dc05d83eb007203f41db81b70e324c249898189076e004c08190031f823ffc1aa816682070edc636814302063f2207ec00302aa04dc0ca804100ee02ec1f5803901fa077499540fd81fa1c641db81b780262adc7c240fd80261b2c363825f07d60edc984818901fa3f940818fe883130edc7d78fad02070d540c440fda612015c1db80130396040c8018fff06aa1ea410184b901fa06fc7a44103876e19ac33480e904d608e4036871f0ee60a5419c81fe81770edc00990151f7a0fdc82280e9006e01b438c930906b2225c828407780ee0552020c15500ee010204dcfbd0026405433586cb0cd21b1c1338f1703fe303c2658421013501060aa804107ee164409b8369090e02ec3e581028083164402041959dea19ac32286410cd232f40aa80031da2004c33586cb0cd21b1c1b484871dbe0a1412f828105a1050e009900318da3f3209bc1370b22000c0098669028605541db81951f4a3b447de8faf1f5603a402b83eb04de00e47d681b71f7206ec38c930906b21ea47d984b91e82262424388328377004c7d280e90cd201ac0a681ba836f06dc23181f7073d065676681431f2605540ca83eb1f3d065609b81551f1e06540e7c0131f0906561aa8037076e1644074806d0e324c240c4c4650741059e0e4876282ab050c00181a902aa000c76681a9002619ac36586690d8e0f541e4903520060e44221842104ce3c2c11f845d029a073a0aaced107923eba0a1cf9f0cd619a41f285d6826f3e7c020c66b0cd2173a01cc0391dc6010476840038312000a081c73710e5025e769815e8007059c0ca8003022e057c04b4003800619ac3348c0d000616dc32286410b5a004c3358c310c363c9204bc1671d9a19ac26d809702aa3c6a04bc66b0cd228dc16985288007025c001807787ca3e7a001c09702060fdc0b3866b0cd2173c00182d500ee04dc0af40778cd619143208076800719a433585cf0c8a19040018077986216d2001c6690cd6)) (q (ReplayFast.packedGroup 6 0x1d40738011030a0202026c6f719662fcc28c854d0a3a02bc030802b17d200d4014801d00861cfc00986a9089a24f404c80e702d2013417392b919ca3404578404d80c6004c3548ce504a60a1a01ac01d006a3f1449e804d035100d600e80430e7e018c3b78005013e06a42e6803502850436548810d1a6902be031801d19321534297851d17e6146437b8cb300861cfc0cc800500c2004c34186ad185a052c0cf80af005a039c55e827b1f8a050c1fe823f09e20a9c3e892b5057229da073c6f7000a1dbc031801d00c2004c3548543102e063460a813d13ea06a42e684d70f9e0d7c42480e6815f1cfc5f9819f0a9a018c3b78199029630b428c801d0dee32cc021800500c2004c35486830a862fa405783b70b9a135c3e78143031a305409e89f506be093c073cc8901ce42fc257825315e5039e07385a30421050e14e8fc502da04348e491cf0286451a0b6c29d238a472c8a2814389722832086cfc5084629fa057cbf30dee32cc39f8199185a146400e80430352026440b804c813f027c8e683bb239d027e1e083cd239502660ad8934809b2a042618a82800b1dbc00e86830d5a20a496e81fd0b0a0014086810902da32fc5f94005809a00743b781fd127a06a4031829d0b0a160c37b844d25ba20a403086ad05161f64271800502de139c5fc81830eb62f5445d40058ede0a2c00e806303fa0a7449e81a90b0a4b7437b844d0fb2138c4148f6b00c21a0c35686d11a9214c40a5805524fa001202ac15f02a2220a026c01d00c21a0c02680990431007635686f7003a015404f82810225027e00e873f0ede050c7f8931d2046070c03080551ea61ab4341809f25c6147429785490c56052c9418173036a02bc20a8329134a018c7f0892a815f3fc431585b7002606a40e9805102be12a420c8183015d074e1008103070217420dac3eb147d05ce98e801d0ede050c315812f00aa152481192e30bfe23e422985d11dba15b48f9414380aa4c742a4852f0ede007403086830dee17f42c2814302e6015498e85490dee17f40a1893d0a5e408c031879d092105ce1118452815f3fc40b9815f015d015602a801d021a18ac0b0d31d025f1bdc237410d8dee113449e863080ab027c084801d00aa1dbc2c2820100c21a0c35681da821332bc1fa81a8813f00743b780610d061ab437b80470516076c100844d127a16143d281a9013e0f041e691ae813f46c41dd91b6803b007404f80f101f203d414c80cb018e1a0c37b873f0ede1e646598bf319321b44132810909ae04346bb81b4821b1cfc015873904ed042607086310ed609c2070c1a917e61bdc6598caf255633bc616814b078a057c0a885ae813f00744af80630545007604f826f0d06097400e8d4900c214c40e9401d813e09bc37b89af0ede16dc04f826f04ba018400986a90dee0384084848d035204342268fdb204600741df8a4f025e130c2958b8a825f2e645418b75170a087c588410d821212343b780630192027c13786f70ba217f40a1891a8213027c07d40e1813e122c07d40af825e15f40a88a21143e286c0708a18813f02bc36686d104be0a040cc809f052a14bc2a6409f815e0a040cc86cd0a2e1b4412f8519100609cc03080c9013e04240b081e1021a052c014810f045d078605786cd0da2145c28c825f100609cc031873f0502027c084892a82c31cfc03181e1125504262a6873f03321dbc40186830d5a215c39c81090f4e05820f0c73f03321dbc34186ad0dee33041b58161836a06a40b081e0852b22cc81142818a924c72139c6f712a22944226839106a209c64a881a914a21dbc34186ad195e16942d390230702243407240af8ad601843418d490a6214bc13980c9002202bc41a827112a2124450742718dee15ac6a4852f0a6209cc06480af00c21a0c00888350d5a116c28e828108ee1dbc2db80930f9e3f6c00986a904e2127c14a8b7d0c062dfa14ac6a9249e21e41ff8bba850f2d643018b5a85031bdc3bf80ae84e32e6c5cc8b7501a62e12057c56b0d063524298852f04e6032437b83a704e206a437b88f913ee14c439f8063100602bc00a8277829624aa139c0df01e62fca138c6f704e2208c2aa42718d060edc6a4852f0d5a07444e0827107aa0f248d74271a1020eec83f426f8d9a334212dc7390aad06160e18061030a0ca440041b58b9a018c1fa81b502962154495425980c2004a001c00304b5088e00182228433000c10c424f80060a1a11fc003082d082e0018c688373000c0dc420580060a82101c0030d150406001810083ef000c69541e3800622720f0c003134d076e001888883a3000c51341cf80061fb20b9c00302e5072e0018576837f000c19941bb800635aa0b7c00302dd00160018004836f000c65541ab800632920cbc00314dd06560018a4a8323000c6044189800616720b6c003107505ae001852082cf000c570416180061f6a0aac0030961052600189c88287000c665413f800624ea09bc003128d04c600181e08227000c12c410780064a72081c00303b503f6001926081d7000c36940e58006197a062c42903da092205fc63508d63c4a05dc5130025026e7b081e2807b000c28c86fb060e17fc01c803d0a4202ac6438a430b7620841008ac28067018c16740138026018c5a98b13165a00cc0c88bad011f17bc0ce4033965a065c5d283150d4a) (q (ReplayFast.packedGroup 6 0x996274854084c313a4254425d89d2167a009c40b0025096e204801284af101c00942558a0a004a128c4ff0025093e29a8012848f14cc009417d82fa004a120c4a5002508fe28a8012847b0c0c2a841b98d5a06e2015c6ad005502e600280b8841f0c14107423b8cc60dda117c5ef1871074e0e981ad162908460f6817a823b084408e90f5047243ea08ec11d047908b659484c1165d088e8f7916f09da47c2110c7e50bb5087e1f983790351084e2b381a88417082c1d740b185560aa4058417f82fe01d2108d1bf21ca08ec8e3416f8bfe05ba0b0d25702c1083e1588482840b1d345a7420186060d4a0fbc37d053506b60d68c6280f706b403d415d835a05720f0c1ad146d076e0d6860c83a706b417641d1835a23920e1c1ad178507060d68752836b06b49c8419f835a32320cdc1ad155106660d68d4281db06b40764197835a297a0cac1ad0931064e0d688e8831f06b49c7418d835a345a0c4c1ad1ac506160d68c9e830706b46fd417b835a33fa0b9c1ad182105b60d68c8082c706b47024161835a360a0adc1ad1c1d053e0d68a8e828706b455d413f835a319a09ec1ad1a1904be0d68bb4825306b45e54121835a30ea089c1ad17f904360d68c48820306b46dd40fd835a387a073c1ad1ce503860d68e9881ab06b469d40b5835a3942058c1ad19a902be0d68d5a815b06b455a409f835a2d2204ec1ad15c9020e0d68b80810306b4614407f835a2e7a03cc1ad17b501d60d68b0080e706b459b4065835a2b4a030c1ad154d017e0d680ad0d462ef2027c1ad0b8901360d688dd1a6d01260bd8012807b0a1410a8289186500d69858589056500ce985858917bd00ae06586b1042500862a581a8803b04a444c400f8a3605e40be8162800f146400782210bfa034400e8007032a1bec269805f13a6027200ec00f01a214641a285fd00c600742e4819314bd007600785190442001c20c858b0139003e0078063000e0082007c00f003a0c9c61b401d8a3204fc12b825500c600f4003801d142e12ac2c79181006a468200ec0070b25003e031803d000e0c2428c86fb020201941c88c4d0bae053c8da4007868e003c003803d003a133c0a7401d800e003c01e8391068e31342eb91b4800f003c0d486fb0a3217f4110834501a2134c0ca805f000e028405289c115424e9c1c98491081e0ee2007c519186e00cc1a38519048e1234242801b003a00ac00780b1046e30347608bbd169216445c08b37009e2f2a00ec99b0df614640418241003900ae61b8519005600ce1938220805700ac00d80b1068e06b4019403583d201940e04033977a19b430289488057146412386fb006600ac96d8c17210900ae015907e80671bec00d83b7029a146411b830903160ce40008735027e088401a90db0226095c1289183232e00cc8c84035831608dc1db814d0e6a14644698c170732438c315825704a246248ce9193006709ac41b402b80e61e448da401d8df614644558671129900663088012800b1a0c37b80630e7e0014019802b06ca0d9c00c92db003a14642a48855040a24aa00ec76f000a00640c792db00661ab434181890056238c0a5815f07d6215411985811b010066019802b00321cfc03180050332052c0308a0f03061dbc00e80130d521bdc6598855016a24ac1f781a9006a018c6728a7504a629ea01ac18d078227d2019d023061e00cc00e80050ede0fac50786f709ae17341ba8061002600d403187cf00261aa41eb80268067408c187876f0b6e018c00e81a90066283c23b80490e2a2d442618b4e80932bd42618af280670074002818f20464c7429880330ede018c34186ad0dee012403a85d08093001498e85170a920e4c024804c80eb15ec2c0820701d6328418682eb02220392026d31d0a620064002801d0dee32cc05a80e0806b2b9c5748a7515e613d41b94033800a1bdc2268391000a1bdc22689c70a2e325c002818f0dee4c74298814b19410066002836102c1001639f8005006500460f7820e800b00143b786830dee004426b803507ca06645078d77005600640a580d4806b1bdc00884d7003a018c3b785cd000a16dc0308013021211dc2439023061e1aa43e780270e2a2b9c5748afb15fa2bc457a855902423402013c35f16462d5c584872f16b100468118011006a11ac00e86830d5a1bdc98e87a50f1a07dc0e88531089a009c1758329066e03f201ac0110e7e1f7c0d4800500c600742718a0d098607aa008c005033215345078109025e00ac12d8984800b00143b7873f003a018434186ad0dee00441f481a9138202643d282c5204629442268557032e00641c3890d0f221e646598261081a3f14086918280231cfc3b7806100220fc403f879100f203dc0d489c102b2005400c8035009a051c00e80610dee0a0433884910102204c7e2807481031b3c7f74075803a018c0d48477000a1dbc2db86f70ce2124440985d111de0c3c53a871502da2d3c1bd8aae809b0184341819b185a0ed41d88182806b062c40b819b030500460028063003a0a7401a8011013e06a201ac73f003a018c026835f17e61f3c37b8cb30a32153428e80af00c200ac5f480350052010c00986a9053a0b24008809901ce05a412987cf09ea08b2008c73f00c60b3c37b8cb317e61b4428c854d015e01840158be9006a00a4297801d00861cfc0cc868302b6) (ReplayFast.packedGroup 6 0x100c06a40df80ee029410840d58de60b8c22c819510a1030e37982e308b206543a140bfa106035c8404061817e123a026c2e50626018402680b58bce0c4a026c193009901865a780b5027a179c0ce404d80060b940308123009a491a056c1ed01a902761ba852c80c30274030819d015902960c181230285028601482af2552075c60d8c02812327940d4811c81030c1418981510345005612c8015000e02440e192370e7a1474187831308060aac53882bb043a1dd436e8080802b096421086f30cce0b6418984030c06070c34392370e7a317400a830f053a03b427291db043a044a048c6030625023634381c2810f010c7a6404f809e146c03bc5f10105013e14d823f010e0b9404687e5009e1b34007872302d21aa404f920900ee045c3e28878811b146411f86a90fca207495c804f010e023409c8312811b11ec5c440878a36020a027c04f0a3208fc28d808702b6147c0b140878be21b0c28e82e3083e0c3c3f28519047e1aa4366800f0da2021c046851f1b2a2d0408f8b14811b08fc35486cd001e1b440c28189023e2d42043c6a90c0e1b9c40e8785011a147c6ca82e9010e048411c9256811b06145a88081052226ea027c51901c208fa025c3050006003c059805f0d9a1b040278c3500963aac3bf404f801e1f94189805f0bca05a40be808308061a9c8fe829a801f1ac400781bb1311003e07f804f0be601cc00180ed0536199455c800f0251022e2a7867104c9017e360800300bd013e001807480930df414a4013800602ca007c003060a06fc059400385061ac400783230652004c2ff80ab0a3605ac370804902fa0bcc17888650006275c3ea88cb104d012664380138506003c191804900260cac194830f009e0c4c1728305003a05f411f8247034a022c54e40498506003c00986e506560ca402783050d6214642978f2d01be028444881a505e2072c28c86e30dca33dc2aa81e3075a175c4f740138506004c28c8d4880270a0c0078323061e0c4c172804f060a00740be823f002606d402482410122012c17e401d8ea2020c3538663080600746ca8b4f06fa1c1a00ec5e90d4e198c2ec8703003a067c4dd861b1231007620186a70cc607dc383400f801e0a0c37a81e0801f013c3a883130bd2023410d82270452030c126824b001e029400e851d01ce05a40be872318ee060a073c305011a030c1268227049608a4007804f0ea20c4c2ad85e90cc6039c0cb938681cf08fc0d240a5811a089c11480c3049a092c0078283060a013c18982e50ca20be4052817c803b12f4141400f85060b8c25e86b102d6321c4aa8179035e007400740c3811a030c423830505061ac428d80ab0bfe08a46488c871ae60bd449282e30005030e046822704363244189828305ca013c3a88305014a05f411f82f90cba0a9c328801304ae11d4123824f07fa1b0406f89e101421fcc13381a7256a0ada052c7510ab617a4353866305c6065425e851d0bb2493c0bd8abf02c502360278283060a0bdc328808d08ea1b04100408d860a0bdc3288283011a1b0423a408d85060c140df82f70ca2197417d817d02ea083c02786b1011a0b440e281cd1f9e06444aa8b6d02b9023606e87e109790136154804c81131814189404f86261814027812880f7181405a404f8bfa013c083823f05c6039c67d404f85a201ec18285fd0626013c4eb825f04ce029415080d10bfa1a1c66385c92856311a027c07b060a17f4044804f04cd02262fe829901ce01ec06180d104ba0c1404681bf014a028424980df02ea0cac460827b070a066c14b920e809f0c142fe807b0532039c06181cd0452034412e808d037e0b94189804f051a3c1c0b88161061e0be425e81790c9a1a1c04441618cce1a9c0b089bb080620946ca4171928208a403d83050532039c046865b05620bbc17a8089083a2912061c305037e03245a58329047a194425e407b83d20c4c35382e5009e01ea046c5fd011a030c06785f724560a8a073c3050bfa039c1ba851d037e0b94333831301a205c435384031dca1c1c5c440e7829e0c4c14f840301a20c142fe81bf0d4e013c0738093055a066c216869b04410ab643882a18c06070a073c29f01a2005418285fd037e0b442128a1d01cd0a66172831301a2013c18286b102fa08fc6518299048e093c37186df19220bec17c821b044e1974153865b01be095c05083fd25421e840d38c4712da045c0e181e9057a157c4c64299847e05f418281b50092004c048865906de0a6214fc0d101050a662fe82fd149a15841ce41b582fa08fc12d415182d205420cbc403010505be14c81b5060e05bc0cb41b583861d4400382e5036a311214cc751181a070c2ac80070106065c12c829b093a30720f0c2e308e9043e0cc810108560f5a072c10f01c90546993817c800f001c0318042829f0b8c6f44043810a053a003cc37022e001a00ac47104b9001e50b8a550a32018c18481a3037a001c14c848700863aac00a814b02a2057c0f04299942e295407986fb0a3219c41a680630612068c4e082d50922057c22292ed03750a5e90884ed22e50a563318524831f01b4599400b9e9a0c5400540e788da1f82070c18f01c2147c073406f876e01ba035c3b700d501c61db807083530f240d4428787aa06a2140c3d9035109de1e381a884e70f4c0d4427187b606a2135c4c90351)))) (q (q (ReplayFast.packedGroup 6 0x1c6c096806e8023018c0e480370b6e002400881f5046e0a7418f4011839217bc01b85b7001200442f786250ffa1ddc33193b11d59004603181f3046e0a7421c4009800603a40138051006e072467687190e364c4c30780090b9a00f403180111f3202ba01ec06303ea08dc45440098006018c0138051007a03a401b8ced0e324c4c636859100ce44b48d2876f010a0b3c0a681570eca115c5048009063206cc8a6405180c6000c01380e900ce44b48d280530a8600144a8808300ba1a94167814d00e2153438c9313041a1734028918680a744b40298085011e018c02d804f00e70c94692405184da0a34028881f0c563fc40fe8133038e02d47af82091fb64dba029c0030002019c8d286830de21dbc2e685cb230e207c04681d90406042201ec0e9006e03643dd402780060a3489680b10182014c0618029005a2154013876f010a1a94047918d03ba00f426b86c1054a3064039403d800644b405880c100a6030c0148855005a009c3b7918d010a023c8dd80850d4a00f452c80e2804f000c0318375051a16dc2e685cb0732211c45481eb067e009c148857315f9030e00180c30182463410a8003225a014c00080670d0a4ca41fc80cf06c216a40aa802e8187172c10a918c8183000c03383fb0b960424266918c816344b405880c118624632060c00300ce17341fd40b1a25a469414680010162023430d91d6816b014440f81fd1fe20e640eb88650265023600186950d2e3e742e6819103b2023408540b18006075461893950bfa15fc7f58685040e055418582bf071902be01b81c90f763bfc18e81f4815b1fd4065876a814b018c5a8408f84860172046c585039649540fe405d962a2c14001809f0dee1134046807b0cca19ec047838b1802017204fc6091631023e00186f71965023658283150113018c584406f806e01ba043c8c704522fb2042cb931742020c2608bb6810729ac0018083170602145df808712a22f142538b92810f2e4c2098ba0810b000c0418b830dee11345e285f117262e8459c84a1093629ac5e4855f087e2c7a041c00317262e8447c8412810317c42f78cf880f72e1403d808100c62d3c5c480c1165102060018b9301021dbc2e584d881032e1403d807f84d62e2203dc003000a2e4c587807b00062e2c11589ca80f7018c5a7808f1651018e031800280f302ec0d540778af6081a03acaeb03de2d0a039c33f018901960368b1880bf3c54247405b969e2d442608b54809f08b4595404d809a029c14390a8809b429c0d49214809706841d28bc4808742740d4828723f64b7c8fc4039853a12dc50682228047104c5cb401f800608cc0a4848e803b424c14391e880372d5c5988bbf22b22c5a00ac0030e7e018c8d5826b0765004e001841b0d0a084a007c48f0211001e08880e480070b9414d807f000613040974003800e000c0078013003a006c05784130311001e09486a50006001c05a81ed00e5003e00786ab016a0aac00a400f8cce000c00f86ad00260b8c37a816b062605fc00f8013001e027a00fc04b003e000c0038988803f066405a81da80070b9400180b506261a9c00f863b0029007e14d83130d4e02d400f863d0936491c001812300c9007e001801f02461f9405a83130d4e17640328a5b03a1007e3f280b506261a9c30386e71e9a063414187e5016a0c4c35380030c0e1b9c00984c10826008c00f86f31099008e05a800306261a9c14184130982074c0098023131607fa007c05f001d000e01c82d9001e017c00183130d4e0b94333804f016a01ec04480fd1a0202b495c8117010100e605a82e5013e00e40218073016210ac0268667033a043c086404d8cce044c78c8312808700e402180890201010e01c842b013e0b940278043009a22140bd404d8616013c2444043861602d402d819d091203f201cc0ff05ca199c05a809f0d5620743c28313007201cc47a807480730b94009805b00e5008e02686f30071007e0d68562803b004c28b86f3026e0f3c2fd816e8027004c2a18988802b010c9234013802604bc189801510da000c041825908061aac68092b901850056379800300ee1ab422d801502da0294904401584b2000c18980770c06070c3f282e50aca17f435585db14521a6c1ce85c906ea01041bf4013802a04bc001831300ee007c00e817311b6482434d811704b2100c33381950382008c0b481470126004a00ec01f0de60c4c001801d0f2d007e09f8313000601e437986ab0fca0f5c00ec30f0039005600a812e803b180c0468474802b005418982e5000608740038a71061e180c39e81c2802b000c03c801502e5004e00f8d8919a5000e001809f0106053c00e8077010a003c00986c10626096435382e501fe01fc3339257093e493c187851d0c0629140e14085853a007403b82d11ff63fdc30386e705ca021c039401d851a2a6c0764003813e053c03b8313003a1a9c001825903a60b9433386070dce035404280030bf1035617280d509823d340c640d59e9a04f200ec2e500060c4c35380d5003a100c06f401d80060b9403b86a7060600743a880df0d4e000c0e982e50cce038428e82e3097a0c3c10286a705ca199c2ef86a109aa039c1ba854506fd039e2fe82ac81c31a9c13e81d2803b0b8c2b7904f0436007418782f705f612f415881bd1805035600182e50cce0c4c353807701be) (ReplayFast.packedGroup 6 0x30d4045817c803b000400b8025005226ac006839d001e00ac01080cb005a0ebc0848197091e000c36780c70266047c0168029002e230404b804c801b003c01580210002032c01683af021200ec2b480170052160c00f813300be01dc0168017004a00ac46381d70052031c65b854f0086008435882ff0aa6040c071800d098e015400e40778006047a02fc001019600b400783af021200842c1802b0076007c247809d00be15a400b88cb00ee0b8c08e8251043101de00780cb000200b41d781090042160c015803b003e123c04e805f013201da04ec6d1014202ea04cc0c701c600340c04077819600b446580170056075c0128ad904aa047c17f403b8ad2005c01280291356032c06386c10d861b1407280df073a017c9548ad901660892000c017004a00a40108043005600b499185850b020004245803b01d202a40598105032a109a01dc029018e00ec026c145001210d201dc029002e00ac9918001091606dc09980c7130900069918043019600b400783af018e00a407d804d10ae111c0978985013200ec0004043804200ac065802d001e0ebc07c80f1021204ac2c2858100d60c0c9ba4021801e00b401093230086268400b80290056031c2fd8127026601dc04e80ec80ef00a4021801700562684012810b019222dc01688c70d8a0572015c00f0056042c06580c925ca00b41d780c70052052c3098077012314fc031c1610469010e007802d02560082015c0c9022a031c064808f019600b400783af005200ac0a5804302be045c04c8000809b0344051806b01f500ae0268077091e03cc00b8029005a032c06380c9011e201c00783af029614fc021816502be03a409981cf02d6146c09a802b04b6225c031402b8052031c0a580c9005a032c0478261118a0584015407781ca032c016800f075e01dc06380c9011e032c016800f075e122c991806280ef32cc9918108809b003c2e840438012010c0a9813c801f003c0ef80250052005c28580cb005a044a007c077001e17fc02d808303fa01dc00785ff019202f4118805b025202bc04180250052005c28581e7022a169c02680fb08920422026c0c901e611040488139009902f603b80af0d9e009401480170a16032c01688c705ee0774089400f815e01dc02d8083005a009400b800f010e1802007c05b010600b400b8395004602bc026800f02c102be057811f001f016c041802d002e0e540018023001d02be0b4811f017201dc06c86c100a2031c0574077819600b494b805b010604ac0848077017e047c02680e702c1024614280bd0121039e08f865d004a00a400b850b0196031c064802d02220a140a682ff18661b1436882250aa6153c02f40bf8212031c06480e7000604b42478115036e02be0148017026602760a5817280ef01dc01180250052005c28580c9037247ca04cc271017d01de0128029002e142c06c80cb005a047c40381310225018e0b0804c80b703640128029002e142c065802d252e16aa011c0cb114d004e057814f096e2e5a000d12d234a000404c82790046018c04e805b0026038c03b8192813b008c896800101ca32cc677819280ef1ce403b8c9680c7326403140238002051c04e80231711027600084d504d62e12031c5e5000244b40cc807b013a018a0ccc0010e4a2c5204acb27012a2dfa0cbc5fb0ba1065626e807a832700048968063a362469404c82872105016e0738085000201ec26a89fa802317c45bc4001802200048414011802244b201cc06300b500ae03180388037018c00d400580c600aa001c0050005015603180548323094c0014127824e000a0c6c7130005061e0c380028313018c506418580c607aa0c1c44d000505fe03188f682f71f1c001417997ae000a0bac063069505ce031892a817302e400141718712000a0b7c0630b4104560318115000505b6531800282d3018c3ce416780c6275a0b1c7f70005058603187b282bb018c555415b937a000a0abc0631a41054603189fc829f018c2f0414d80c60cd20a4c81b0005051e50780028287018c3b3413fa222000a09ec0630b8504e603184ea826f2fbc001412f97e6000a096c73f000504a60318b028243018c493411f80c627c208ed31d0005044e65c800282234a4c001410f9e02000a086c063221d042e3b78002820f408c001410180c64d0207fc50f000503f6286800281db49bc00140e98d2e000a073c6f10005039637b800281c71a5400140e18d26000a06fc69100050366342800281ab018c6d840cf80c62ac2062c0631b69030e0318b568183018c5a740b580c62d32058c06314f502be031832e811f018c196408d80c62d6a041c5c7000501c62e5800280df018c670406b80c60a72033c06316a901760318b5880af1734001405386ba000a028c35b000500f60318aec806f018c661402780c62cea008d1a500c63db2004c063059d0006001800100ce0fe41fd83610ede46ec042808f0012000c37b846f0a99002e03187b68013018c027800b00b50006004912d0022018c8d282cf029a055c8c680030b9617348d286950002015c7f98c3102ce0a2430991c9229221841348037036601ac38c81e508c2119c8fa889b23ed004603180030b9617342db80090022009c2d987950ffa18942f78b5717720cec304830f20460212013cb19162e17bc3ff882a8023018c8d280110c1e)) (q (ReplayFast.packedGroup 6 0x23200ac0890d6617c400e800a801b0004003800d0023179c046400d818202240c5800300ce003431984d5030e015c0614001800600240038001002a2c54008802b003f179c5d9401180062c540b18011003d00ae00680238d4e2eca00ac00119ca00240038005002a008c016802b07c601c402b8b19162e17bc11d8ceb0d5201e4583402d99ca0c843ee402b8a8e147408e402380020054004800705524c2c3be86d7004600140078779085e151a011d30b256a058c03d83e300ae008c2f78621218a2a22011c16319ca00143a0800d187e18cc05d818703562d0a00ac0070b6e00541f1847b00e2015c5868b7d16f63f6c10b4015802a01ec003802309822dd2011c5f100f6000c672817b0d4e0c4426a8057177500560008009000e008c015801500020c2c00186ad0012001c002800f161a091459e801f0eea1ddc2f28fdb0f0a1e540758c5100ae020c9188585091e082c10d8263021100ae67285b70be2007c58789e70bb21c0c2688025962e015c26a402380020c2c00480070b6e2f3400f8b0f161a11ec58d8021162e020c3018b1880430df42188149012608fc0be81a4803f4dbc35680050d5218cc3538187047e35ec5dd400180063394003806b00022a5457c400183220a447d3875503fa400402b828700023b6a004c38300110076058816b016900260048b0480374a3c58c807100b1002600385b70012020c1708b3280130c045984007803a1a9400d81e90042008c003800d0bde17cc00f8b3100122ba200fc01d0d4a006c0f48021000e00342f7802300e6002c00480c2800f008400e801b03d2001c03980288017199c01e89692615001e0038025016600845948007060a042c0908023004a007400d81e90d4a00240058b311fb60124593400d80f6199c30384290dce4c2c0064009800e0c0c01540078042199c00e801b03d21a9400386070e821b9c9858b20800f008400e801b03d217bc2f38007006601cc06a4007803e0024017830b0bca05442f880310042006c0f480d1000e00b412240338bde007c018802f004202040378885199d001e0688006803f00c40128021003a006c0f486a5021607f44148f6b003e00d42f98033005a03642b2829303f607546bf40358cce181c3a086e7261600cc1eb8036803f199c35285e50d8217744178183003d00c60a1801c805f00740a1801b03d2008401a801d0d4a199c37386070bce1ddc3ca861706760232016c01d0d4a008433386e70c0e179c3bb87950c2e0cec086401f8c1219dc5cd801f258900ae00d80090bfa043c09f815106c200ac003c1f90bfa043c09f83610726001c526402b8dfe05b200dc01b004b05e406c80238216012a00dc01d0036008c0128021005605c406886091aae067430280c48057008c010801d15920674014c6050119009600e862f0fce199c011801b003a0674059803d011a0cc401340238026007200dc023021600745978a8717122c5409186a503da17942f785e7003604dc4da402380f6008400e8023004a00a42608aa2805300740ce85e71519009600e80210162008e01184c10149008e09184c122b22caa010c62f003b042c042400b801218ac08585ff1cae02ac08c881f02ee002c31b40078aca060c35b80d902aa03340af8141000d005e0e4809a802b037406d808f020d004e3028b34800b03a4002400f81c60012004c0090009003663a8b04800302dc7b592dd1052011c000802e800b003c06c80fd00e20144072800502ce055c00691a5002a1dac262400f8342005a006c1670041001606c80fd00e20144072800f001a123c8d28281234e004c05680048027003424791a5006218748f4400d801e270409680130046003406b801d0f564692011c2c500d100764e080d7014e09dc8d29207240a47a407b828b096612540c4846904de1fea006c00f002647fc0188273234a469c3c88045226e003462a4013a5b604ec8d280cb0ed60012007c00f001a2e6c3018526801f036402886c30d82004c03091a50c3a003a009c0d900a2056c009878f025a13148d28d3906da004c36286c1010a008c2218267004a06a4852801d212500968f5801d2415008e13f848f2349008607a82c1138205ba00fc0850a462ec200ec1890a4605fa00bc12d010900560188271213d004e00990a1050e47fa009c0a70352427a007d1a504e2424a002c0d723450006002800101ea03dc0e3802d001e004c01191b72336029c8d88397264616142b784210dde461a009c00101ee003c07790e0801f008c002800101de03d40e3802d0062035c8d7919921ba0e5c99185850ade10843779184801b104c03f4005801a042c00080ef01ee032c06380c9005a005c03e8159023e003c02d83af0c26087c1cb9323109617ec0028cb301210016085811f000a032c01686c301c2114408188cb04a2018a007c05b02160034000801700fa047c0168025010e231c0ac80f70196031c06483af0c26087c1cb9323109617ec0ae81270d8a32cc29f8235001e06c40368065031e310c6a98275062a07b40608123019d003e5db860902e90036085800101ee032c06380c9005a00a407f80ed00a64a5c29f86c10d8a194410f814b072e47840a6812d25ca005400940018042003c2e880210056032c016800f075e031c0148025002e26ac000810901e600ec006839d0d9a065c2478003003a) (q (ReplayFast.packedGroup 4 0x33a45bc817f00ae0104007c48f087100160018007000a015c041800b09aa2ec43018bb28017020c26c400580f600140088003000e002c0b18a87151a180c26a80711515002e00385b7164e2dec04a8b7916fe0aa426a848100e212b42278b7c800b001c0008011000616dc00981f106fa14b42408117056a046c0028a8d1766002c06984d500e22f02005c6a9003100166c78003000e16dc1be8001000a003c2ee818d01a6313c3c1828f0c5a157400582cb002e21a4163400b965e002c599401380061ae2008c12300222cc466481ec8023000c02780030246062c0f686a70621003600480030071002e03884d4801300240148084801300040048013010900260428ce5062a0aa435283d7033a182400492ad0c2e1efa004c5ef062a072430b87c306761d643ca860f0eee07d401f8f4c800300240008085001601cc00080850d4a001c2db8b0f001a2c5c304801a801b000404280070106027a005c0890182000404286a500120aa400580110f01002e0808001010a1a94004800b046e030400380050b6e007400680c306fa134430487ef00ba1b9c038925d00820494218822f0c161c5a006c02b000d00060048007000a1ab4000800d01620054001806701121d0401380b9016a11ec18280c10b6e00ac0618021011900ae041805d0c06) (ReplayFast.packedGroup 3 0x38001161e00140428003162a0094587800900b201c44278b18801317bc0018b15161e16dc26a80711632279c62040058c5e00060038009000600042f7800500ae1ae2002c0011592001c00480030002002c26a801e80030034004800319ca00040038005001e01ec008807100ae092447980130d5601d405c8fc5218a0a4454a4013832220740f68afd15f629b425684ba802301ec0018ce509aa2be40118190801f3394004800d000a01ac0018001000e16dc008801313f206145b98b8b08f6015c00740138006000400384d500ae2a540f786b8802301ac00080070b6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32997 : (runProg 6 (evenMask 217) (s32997,get4 s32997 0) p32997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h55 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32997 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z6503,(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4671,(R Z7742 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1877,(R Z5248 u106 106),Z1877,Z1877⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5719 u107 107),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z194,(R (R Z4123 u20 20) u84 84),(R (R Z6786 u16 16) u80 80),Z194⟩,⟨(R u71 Z1161 71),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,(R Z5371 u90 90),Z2057,Z2057⟩,⟨(R u57 Z3034 57),(R Z5828 u117 117),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4259 u90 90),(R Z6995 u28 28),(R u1 Z392 1)⟩,⟨(R u126 Z1530 126),(R (R Z5071 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,(R Z5463 u91 91),Z2334,Z2334⟩,⟨Z3318,Z6052,Z3318,Z3318⟩⟩,⟨⟨Z646,(R Z4455 u117 117),(R (R (R Z7401 u16 16) u28 28) u80 80),Z646⟩,⟨Z1736,(R (R Z5146 u20 20) u84 84),Z1736,Z1736⟩,⟨Z2598,(R Z5599 u107 107),Z2598,Z2598⟩,⟨Z3572,(R (R Z6300 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z6552 u28 28),(R u65 Z27 65)⟩,⟨Z1046,(R Z4747 u117 117),Z7801,Z1046⟩,⟨Z1924,(R Z5276 u106 106),Z1924,Z1924⟩,⟨(R u56 Z2894 56),(R (R Z5753 u106 106) u107 107),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z287,(R (R Z4148 u20 20) u84 84),(R Z6841 u28 28),Z287⟩,⟨(R Z1232 u120 120),(R (R Z4956 u91 91) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z5389 u90 90) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3123 u108 108),Z5862,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z456,(R Z4294 u90 90),(R (R Z7070 u16 16) u80 80),Z456⟩,⟨Z1582,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1582,Z1582⟩,⟨Z2404,(R (R Z5484 u91 91) u117 117),Z2404,Z2404⟩,⟨Z3372,Z6120,Z3372,Z3372⟩⟩,⟨⟨(R Z700 u80 80),Z4531,(R (R (R Z7445 u16 16) u28 28) u80 80),(R Z700 u80 80)⟩,⟨Z1788,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1788,Z1788⟩,⟨(R u55 Z2631 55),(R Z5628 u117 117),(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3632,Z6352,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,Z6636,(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),(R (R Z4789 u90 90) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1962,Z5302,Z1962,Z1962⟩,⟨(R u121 Z2949 121),(R Z5774 u106 106),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4182 u20 20) u84 84),Z6919,(R u7 Z317 7)⟩,⟨Z1352,(R Z5014 u106 106),Z1352,Z1352⟩,⟨(R u44 Z2243 44),(R Z5417 u90 90),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3201 126),Z5956,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z520,(R Z4340 u91 91),(R (R Z7195 u16 16) u80 80),Z520⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5108 u20 20) u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),Z5513,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3445,Z6178,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4576 u106 106) u117 117),Z7507,(R u71 Z749 71)⟩,⟨(R u44 Z1823 44),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2678 56),(R (R Z5663 u106 106) u107 107),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3690,Z6406,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,Z6719,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z4862 u106 106),Z1125,Z1125⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5345 u90 90),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5798 u107 107) u117 117),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4215 u106 106),(R (R Z6941 u16 16) u80 80),Z334⟩,⟨Z1464,(R Z5052 u117 117),Z1464,Z1464⟩,⟨(R u44 Z2259 44),(R Z5437 u91 91),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3244,Z5996,Z3244,Z3244⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4387 u107 107),(R (R Z7302 u16 16) u80 80),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1689 65),(R (R Z5127 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),(R Z5552 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z6245,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),Z4631,(R Z7647 u28 28),(R u65 Z853 65)⟩,⟨Z1845,(R Z5211 u91 91),Z1845,Z1845⟩,⟨(R u55 Z2735 55),Z5691,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3763,(R Z6456 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z6512,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z4704,(R Z7749 u28 28),(R Z938 u20 20)⟩,⟨Z1894,(R Z5258 u106 106),Z1894,Z1894⟩,⟨(R u56 (R u55 Z2830 55) 56),(R Z5728 u117 117),(R u56 (R u55 Z2830 55) 56),(R u56 (R u55 Z2830 55) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4128 u20 20) u84 84) u90 90),Z6795,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z4915 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,(R (R Z5375 u90 90) u106 106),Z2069,Z2069⟩,⟨(R (R Z3069 u91 91) u107 107),Z5837,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4271 u90 90),Z7016,(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2344,(R (R Z5467 u91 91) u106 106),Z2344,Z2344⟩,⟨Z3325,Z6068,Z3325,Z3325⟩⟩,⟨⟨Z651,Z4496,(R (R Z7409 u16 16) u80 80),Z651⟩,⟨Z1750,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1750,Z1750⟩,⟨Z2608,(R Z5610 u106 106),Z2608,Z2608⟩,⟨Z3594,(R (R (R Z6310 u16 16) u28 28) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z6576,(R u65 Z31 65)⟩,⟨Z1054,(R (R Z4757 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1937,(R Z5283 u107 107),Z1937,Z1937⟩,⟨(R u57 Z2936 57),(R (R Z5759 u106 106) u107 107),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z292,(R (R (R Z4154 u20 20) u84 84) u107 107),Z6849,Z292⟩,⟨(R u57 Z1239 57),Z4968,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5393 u90 90) u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5871 u117 117),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z477,(R Z4311 u90 90),(R (R Z7075 u16 16) u80 80),Z477⟩,⟨Z1594,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1594,Z1594⟩,⟨Z2429,(R Z5489 u91 91),Z2429,Z2429⟩,⟨Z3384,(R Z6130 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z704 u80 80),Z4551,(R (R Z7456 u16 16) u80 80),(R Z704 u80 80)⟩,⟨Z1794,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1794,Z1794⟩,⟨Z2655,(R Z5634 u117 117),Z2655,Z2655⟩,⟨Z3644,(R Z6362 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u107 107),Z6653,(R u65 Z65 65)⟩,⟨Z1103,(R Z4799 u91 91),Z1103,Z1103⟩,⟨Z1969,Z5312,Z1969,Z1969⟩,⟨(R u121 Z2953 121),(R (R Z5779 u106 106) u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4187 u20 20) u84 84),Z6925,(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z5020 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2247 44),(R (R Z5422 u91 91) u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z3205 126),Z5966,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4352 u91 91),Z7243,(R (R Z544 u91 91) u107 107)⟩,⟨Z1650,(R (R Z5113 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2482,Z5520,Z2482,Z2482⟩,⟨Z3455,Z6190,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z814 1),(R Z4592 u107 107),Z7517,(R u1 Z814 1)⟩,⟨(R u44 Z1827 44),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2695,(R (R Z5668 u106 106) u117 117),Z2695,Z2695⟩,⟨Z3713,Z6418,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4088 u107 107),Z6739,(R Z162 u20 20)⟩,⟨Z1129,(R Z4869 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5352 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5806 u107 107),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4220 u107 107),Z6954,(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z5443 u91 91),Z2295,Z2295⟩,⟨(R Z3259 u119 119),Z6004,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z599,(R Z4405 u117 117),(R Z7333 u28 28),Z599⟩,⟨(R u65 Z1698 65),(R (R Z5132 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z5560,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z6260,Z3531,Z3531⟩⟩,⟨⟨Z864,Z4647,(R Z7689 u28 28),Z864⟩,⟨Z1854,(R (R Z5218 u91 91) u117 117),Z1854,Z1854⟩,⟨(R u62 Z2777 62),(R Z5698 u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z6466,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z6516,(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4716 u117 117),(R Z7760 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z1899,Z5266,Z1899,Z1899⟩,⟨(R u55 Z2842 55),(R Z5739 u117 117),(R u55 Z2842 55),(R u55 Z2842 55)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4136 u20 20) u84 84),Z6818,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1197 56),Z4926,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2079 u120 120),(R (R Z5380 u90 90) u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3102,(R Z5843 u117 117),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4276 u90 90) u106 106),Z7037,(R u65 Z428 65)⟩,⟨Z1554,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1554,Z1554⟩,⟨(R u126 Z2377 126),(R (R Z5474 u91 91) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3331,Z6082,Z3331,Z3331⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4511,(R (R Z7426 u16 16) u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1759 u106 106),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,(R Z5616 u106 106),Z2613,Z2613⟩,⟨Z3613,(R (R Z6320 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z6594,Z35⟩,⟨(R Z1073 u117 117),(R (R Z4762 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1950 u46 46),(R Z5288 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2941 57),(R (R Z5764 u106 106) u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z296,(R (R Z4164 u20 20) u84 84),Z6861,Z296⟩,⟨(R u121 Z1280 121),Z4986,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R (R Z5399 u90 90) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z5898,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4322 u91 91),Z7116,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1602 u91 91),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2437,(R (R Z5495 u91 91) u117 117),Z2437,Z2437⟩,⟨Z3390,Z6148,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4559 u106 106),(R (R Z7463 u16 16) u80 80),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),(R (R Z5173 u20 20) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2663,(R Z5639 u117 117),Z2663,Z2663⟩,⟨Z3651,Z6376,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4050 u20 20) u84 84),Z6666,(R u65 Z69 65)⟩,⟨Z1112,Z4813,Z1112,Z1112⟩,⟨Z1974,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1974,Z1974⟩,⟨(R u121 Z2957 121),(R Z5788 u106 106),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4195 u91 91),(R (R Z6932 u16 16) u80 80),(R u71 Z326 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5025 u107 107) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2251 44),(R Z5426 u91 91),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 Z3209 126),Z5974,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4364 u91 91),Z7285,(R u44 Z550 44)⟩,⟨(R Z1658 u80 80),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2504 u80 80),Z5541,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3489,Z6208,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4607 u107 107) u117 117),(R Z7588 u28 28),(R u1 Z828 1)⟩,⟨Z1831,(R (R Z5198 u90 90) u106 106),Z1831,Z1831⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5673 u107 107),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3737,Z6428,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4096,Z6756,(R Z166 u20 20)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z4875 u107 107),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u71 Z2018 71),(R Z5356 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R (R Z5813 u107 107) u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4231,(R Z6972 u28 28),(R u71 Z363 71)⟩,⟨Z1485,(R (R Z5062 u20 20) u84 84),Z1485,Z1485⟩,⟨(R Z2316 u46 46),(R Z5453 u91 91),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3291 126),Z6018,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z620,Z4423,Z7348,Z620⟩,⟨(R u65 Z1704 65),(R (R Z5137 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z5577 u117 117),Z2576,Z2576⟩,⟨Z3547,Z6271,Z3547,Z3547⟩⟩,⟨⟨Z884,(R Z4658 u117 117),Z7702,Z884⟩,⟨Z1863,Z5234,Z1863,Z1863⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z5704 u117 117),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3801,Z6476,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z6542 u28 28),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),Z4740,Z7780,(R Z969 u91 91)⟩,⟨(R Z1920 u117 117),(R Z5270 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 (R u55 Z2884 55) 56),Z5746,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨Z269,(R (R Z4142 u20 20) u84 84),Z6836,Z269⟩,⟨Z1222,Z4935,Z1222,Z1222⟩,⟨Z2083,(R (R Z5384 u90 90) u107 107),Z2083,Z2083⟩,⟨(R Z3118 u108 108),Z5852,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z446,(R Z4284 u90 90),Z7046,Z446⟩,⟨Z1572,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1572,Z1572⟩,⟨(R u126 Z2390 126),(R (R Z5480 u91 91) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z6104,Z3351,Z3351⟩⟩,⟨⟨Z686,Z4523,(R (R Z7437 u16 16) u80 80),Z686⟩,⟨(R Z1763 u106 106),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,(R (R Z5621 u107 107) u117 117),Z2623,Z2623⟩,⟨Z3617,(R (R Z6331 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,Z6620,(R u1 Z39 1)⟩,⟨Z1077,(R (R Z4767 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1955,(R Z5294 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2945 57),(R Z5769 u106 106),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4171 u20 20) u84 84),Z6875,(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5008 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2198 44),(R Z5406 u90 90),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3197 126),Z5918,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z503,(R (R Z4335 u91 91) u107 107),Z7143,Z503⟩,⟨Z1606,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1606,Z1606⟩,⟨(R Z2449 u107 107),(R (R Z5505 u91 91) u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3427,Z6162,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R Z4567 u106 106),(R (R Z7472 u16 16) u80 80),(R u71 Z742 71)⟩,⟨Z1819,(R (R Z5178 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u56 Z2667 56),(R Z5649 u117 117),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3675,Z6390,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4059 u90 90),Z6702,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z4840 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1981 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R (R Z5792 u107 107) u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4206,(R (R Z6937 u16 16) u80 80),(R u71 Z330 71)⟩,⟨Z1447,(R Z5038 u117 117),Z1447,Z1447⟩,⟨(R u44 Z2255 44),(R (R Z5433 u91 91) u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u55 Z3229 55),Z5986,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z580,Z4375,(R (R Z7298 u16 16) u80 80),Z580⟩,⟨(R u1 Z1672 1),(R (R Z5122 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R (R Z5547 u106 106) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z6226,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),Z4622,Z7636,(R u65 Z845 65)⟩,⟨(R u44 Z1835 44),(R (R Z5204 u90 90) u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u55 Z2722 55),Z5685,(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3754,Z6442,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z189,Z4116,(R (R Z6779 u16 16) u80 80),Z189⟩,⟨(R u7 Z1146 7),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2042 56),(R (R Z5364 u90 90) u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3030 57),Z5821,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,Z6979,(R u71 Z370 71)⟩,⟨Z1496,(R (R Z5066 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2321,(R Z5458 u91 91),Z2321,Z2321⟩,⟨(R u126 Z3303 126),Z6036,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,(R Z4435 u107 107),Z7365,Z631⟩,⟨Z1724,(R (R Z5141 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2586,Z5586,Z2586,Z2586⟩,⟨Z3566,Z6286,Z3566,Z3566⟩⟩,⟨⟨Z909,Z4666,(R Z7733 u28 28),Z909⟩,⟨(R Z1869 u108 108),Z5242,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 Z2792 62),(R (R Z5713 u106 106) u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3823,(R Z6494 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z6506,(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4672,(R Z7743 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R Z5249 u107 107),Z1879,Z1879⟩,⟨(R u56 (R u55 Z2826 55) 56),(R (R Z5721 u107 107) u117 117),(R u56 (R u55 Z2826 55) 56),(R u56 (R u55 Z2826 55) 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4124 u20 20) u84 84),(R (R Z6788 u16 16) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,(R Z5372 u90 90),Z2058,Z2058⟩,⟨(R u121 Z3045 121),Z5831,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4263 u90 90),(R Z6996 u28 28),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),(R (R Z5072 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R (R (R Z5464 u91 91) u106 106) u107 107),Z2336,Z2336⟩,⟨Z3319,Z6056,Z3319,Z3319⟩⟩,⟨⟨Z647,Z4467,(R (R Z7403 u16 16) u80 80),Z647⟩,⟨Z1739,(R (R Z5147 u20 20) u84 84),Z1739,Z1739⟩,⟨Z2599,Z5606,Z2599,Z2599⟩,⟨Z3574,(R (R Z6304 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z6560 u28 28),(R u65 Z28 65)⟩,⟨Z1047,(R (R Z4751 u20 20) u84 84),Z7810,Z1047⟩,⟨Z1925,(R Z5277 u107 107),Z1925,Z1925⟩,⟨(R u56 Z2897 56),(R (R Z5754 u106 106) u107 107),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z288,(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z6843 u28 28),Z288⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4957 u91 91) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),(R Z5390 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3124,(R Z5864 u117 117),Z3124,Z3124⟩⟩,⟨⟨Z459,(R (R Z4300 u90 90) u117 117),(R (R (R Z7072 u16 16) u28 28) u80 80),Z459⟩,⟨Z1583,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1583,Z1583⟩,⟨Z2407,(R Z5486 u91 91),Z2407,Z2407⟩,⟨Z3373,Z6124,Z3373,Z3373⟩⟩,⟨⟨(R Z701 u80 80),(R Z4539 u117 117),(R (R (R Z7446 u16 16) u28 28) u80 80),(R Z701 u80 80)⟩,⟨Z1789,(R (R Z5165 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u55 Z2632 55),Z5630,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3633,Z6356,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4010 u106 106),Z6644,(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),(R (R Z4790 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1963,(R Z5303 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2950 121),(R (R Z5775 u106 106) u117 117),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4183 u20 20) u84 84),Z6920,(R u71 Z318 71)⟩,⟨Z1358,(R Z5016 u106 106),Z1358,Z1358⟩,⟨(R u44 Z2244 44),(R Z5418 u91 91),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3202 126),Z5958,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4342 u91 91),(R (R Z7200 u16 16) u80 80),(R Z540 u91 91)⟩,⟨Z1637,(R (R Z5109 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2454,Z5514,Z2454,Z2454⟩,⟨Z3446,Z6180,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z4584 u106 106),(R Z7512 u28 28),(R u71 Z751 71)⟩,⟨Z1824,(R (R Z5185 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2680,(R Z5664 u106 106),Z2680,Z2680⟩,⟨Z3691,Z6408,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4083 u106 106),Z6720,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R (R Z4864 u106 106) u117 117),Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R Z5346 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5800 u107 107),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4216 u106 106),(R (R Z6944 u16 16) u80 80),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R Z5053 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2260 44),(R (R Z5439 u91 91) u117 117),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3247,Z5998,Z3247,Z3247⟩⟩,⟨⟨(R Z596 u108 108),(R Z4388 u107 107),Z7321,(R Z596 u108 108)⟩,⟨(R u65 Z1692 65),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2525 57),(R Z5557 u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3524,Z6248,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R Z4635 u117 117),Z7654,(R u65 Z854 65)⟩,⟨Z1848,(R (R Z5212 u91 91) u106 106),Z1848,Z1848⟩,⟨Z2744,Z5692,Z2744,Z2744⟩,⟨Z3764,Z6460,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,Z6513,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z4706,(R Z7751 u28 28),(R Z940 u20 20)⟩,⟨Z1895,Z5261,Z1895,Z1895⟩,⟨(R u56 (R u55 Z2834 55) 56),Z5731,(R u56 (R u55 Z2834 55) 56),(R u56 (R u55 Z2834 55) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4130 u20 20) u84 84) u91 91),Z6799,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1177 u119 119),(R (R Z4916 u20 20) u84 84),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2071,(R (R Z5376 u90 90) u106 106),Z2071,Z2071⟩,⟨Z3071,(R Z5839 u117 117),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4272 u90 90),Z7019,(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2345,(R (R (R Z5469 u91 91) u106 106) u117 117),Z2345,Z2345⟩,⟨Z3326,Z6074,Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4498 u117 117),(R (R (R Z7413 u16 16) u28 28) u80 80),Z652⟩,⟨Z1751,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1751,Z1751⟩,⟨Z2610,(R Z5611 u106 106),Z2610,Z2610⟩,⟨Z3595,(R (R (R Z6312 u16 16) u28 28) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,Z6580,(R u65 Z32 65)⟩,⟨Z1060,(R (R (R Z4758 u20 20) u84 84) u106 106),Z1060,Z1060⟩,⟨(R Z1945 u46 46),(R Z5284 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2938 57),(R (R Z5760 u106 106) u107 107),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z293,(R (R Z4158 u20 20) u84 84),Z6856,Z293⟩,⟨(R u57 Z1242 57),Z4971,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2140 44),(R Z5395 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5878,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4312 u90 90),(R (R Z7076 u16 16) u80 80),(R Z487 u90 90)⟩,⟨Z1595,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1595,Z1595⟩,⟨Z2430,(R (R Z5490 u91 91) u117 117),Z2430,Z2430⟩,⟨Z3385,(R Z6132 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R Z4554 u106 106) u107 107),(R (R Z7458 u16 16) u80 80),Z705⟩,⟨Z1797,(R (R Z5170 u20 20) u84 84),Z1797,Z1797⟩,⟨(R Z2660 u119 119),Z5636,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3645,Z6366,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,Z6654,(R u65 Z66 65)⟩,⟨Z1105,(R Z4800 u91 91),Z1105,Z1105⟩,⟨Z1971,(R (R Z5313 u90 90) u91 91),Z1971,Z1971⟩,⟨(R u121 Z2954 121),(R Z5782 u106 106),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4188 u20 20) u84 84),Z6926,(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R Z5021 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2248 44),(R Z5423 u91 91),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z3206 126),Z5968,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4355 u91 91) u117 117),Z7258,(R (R Z545 u91 91) u107 107)⟩,⟨Z1654,(R (R Z5114 u20 20) u84 84),Z1654,Z1654⟩,⟨Z2488,Z5534,Z2488,Z2488⟩,⟨Z3456,Z6192,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R Z4594 u107 107),Z7539,(R u1 Z817 1)⟩,⟨Z1828,(R (R Z5192 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2700,(R Z5670 u106 106),Z2700,Z2700⟩,⟨Z3715,Z6420,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,Z4091,Z6741,Z163⟩,⟨(R u7 Z1132 7),(R Z4870 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R (R Z5353 u90 90) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z5807 u107 107) u117 117),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4223,Z6962,(R u7 Z341 7)⟩,⟨Z1474,(R (R Z5059 u20 20) u84 84),Z1474,Z1474⟩,⟨Z2308,(R (R Z5444 u91 91) u106 106),Z2308,Z2308⟩,⟨Z3260,Z6008,Z3260,Z3260⟩⟩,⟨⟨Z606,(R Z4407 u117 117),Z7337,Z606⟩,⟨(R u65 Z1700 65),(R (R Z5133 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z5562 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,Z6264,Z3534,Z3534⟩⟩,⟨⟨Z869,Z4648,(R Z7690 u28 28),Z869⟩,⟨Z1856,(R Z5220 u91 91),Z1856,Z1856⟩,⟨(R u62 Z2780 62),Z5700,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,Z6468,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z6524,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4719 u117 117),(R Z7761 u28 28),(R Z966 u84 84)⟩,⟨Z1902,Z5267,Z1902,Z1902⟩,⟨(R u55 Z2851 55),Z5741,(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨Z247,(R (R Z4138 u20 20) u84 84),(R Z6829 u28 28),Z247⟩,⟨(R u56 Z1202 56),(R Z4927 u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2080 u120 120),(R (R Z5381 u90 90) u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3104,Z5846,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4279 u90 90) u107 107),(R (R Z7038 u16 16) u80 80),(R u65 Z430 65)⟩,⟨Z1557,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1557,Z1557⟩,⟨(R u126 Z2382 126),(R (R Z5475 u91 91) u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,Z6083,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4515 u106 106),(R (R Z7432 u16 16) u80 80),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1760 u106 106),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u55 Z2614 55),(R Z5617 u107 107),(R u55 Z2614 55),(R u55 Z2614 55)⟩,⟨Z3614,(R (R Z6322 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3976,Z6596,(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),(R (R Z4763 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,Z5290,Z1951,Z1951⟩,⟨(R u57 Z2942 57),(R Z5766 u106 106),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z297,(R (R Z4166 u20 20) u84 84),Z6864,Z297⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4987 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2194 44),(R Z5401 u90 90),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 Z3181 62),Z5902,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4331 u91 91) u106 106),Z7122,(R (R Z491 u90 90) u106 106)⟩,⟨Z1603,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1603,Z1603⟩,⟨Z2441,(R (R Z5499 u91 91) u117 117),Z2441,Z2441⟩,⟨Z3417,Z6150,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),(R Z4561 u106 106),(R (R Z7465 u16 16) u80 80),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2664 u119 119),Z5642,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3663,Z6378,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4051 u20 20) u84 84),Z6668,(R u65 Z70 65)⟩,⟨Z1114,Z4825,Z1114,Z1114⟩,⟨Z1975,(R (R Z5319 u90 90) u91 91),Z1975,Z1975⟩,⟨(R u121 Z2958 121),(R Z5789 u107 107),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4198,(R (R Z6933 u16 16) u80 80),(R u71 Z327 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5027 u107 107),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u44 Z2252 44),(R (R Z5427 u91 91) u117 117),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 Z3210 126),Z5976,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4367 u91 91),(R (R Z7293 u16 16) u80 80),(R u44 Z555 44)⟩,⟨Z1659,(R (R Z5119 u20 20) u84 84),Z1659,Z1659⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z5542 u106 106) u107 107),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3491,Z6212,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4608 u107 107) u117 117),Z7598,(R u1 Z830 1)⟩,⟨(R u44 Z1832 44),(R (R Z5199 u90 90) u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2716 u84 84),(R (R Z5676 u107 107) u117 117),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3738,Z6430,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z182,Z4104,Z6757,Z182⟩,⟨(R u7 Z1141 7),Z4887,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R (R Z5359 u90 90) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z5816 u107 107),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4236,Z6973,(R u71 Z364 71)⟩,⟨Z1487,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1487,Z1487⟩,⟨(R Z2318 u46 46),(R (R Z5454 u91 91) u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3293 126),Z6020,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z625,Z4427,(R Z7357 u28 28),Z625⟩,⟨Z1706,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1706,Z1706⟩,⟨Z2581,Z5580,Z2581,Z2581⟩,⟨Z3550,Z6272,Z3550,Z3550⟩⟩,⟨⟨(R Z885 u20 20),(R Z4659 u117 117),Z7705,(R Z885 u20 20)⟩,⟨(R Z1865 u108 108),Z5235,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z5708 u106 106) u107 107),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3805,Z6484,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z6544 u28 28),(R u65 Z24 65)⟩,⟨Z1023,(R Z4741 u106 106),Z7789,Z1023⟩,⟨(R Z1921 u117 117),(R Z5272 u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u55 Z2885 55) 56),(R Z5748 u117 117),(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩⟩,⟨⟨Z270,(R (R Z4144 u20 20) u84 84),Z6837,Z270⟩,⟨(R Z1229 u84 84),(R (R Z4942 u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),(R (R Z5385 u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,Z5855,Z3119,Z3119⟩⟩,⟨⟨Z450,(R Z4286 u90 90),Z7055,Z450⟩,⟨Z1577,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1577,Z1577⟩,⟨(R u126 Z2394 126),(R Z5481 u91 91),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3352,(R (R Z6110 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z687,Z4524,(R (R Z7439 u16 16) u80 80),Z687⟩,⟨(R Z1764 u106 106),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u55 Z2625 55),(R Z5623 u107 107),(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3618,(R (R Z6332 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3988 u90 90),Z6622,(R u1 Z41 1)⟩,⟨Z1079,Z4772,Z1079,Z1079⟩,⟨Z1957,Z5296,Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R (R Z5770 u106 106) u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4172 u20 20) u84 84),Z6876,(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5010,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2200,(R Z5407 u90 90),Z2200,Z2200⟩,⟨(R u126 Z3198 126),Z5926,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z514,(R (R Z4336 u91 91) u107 107),Z7165,Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5102 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R Z5508 u91 91),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3428,Z6164,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R Z4572 u106 106),(R (R Z7481 u16 16) u80 80),(R u71 Z745 71)⟩,⟨(R u44 Z1820 44),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2671 56),Z5652,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3677,Z6392,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u90 90),Z6714,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z4842,Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5340 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z5794 u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4211,(R (R Z6938 u16 16) u80 80),(R u71 Z331 71)⟩,⟨Z1458,Z5040,Z1458,Z1458⟩,⟨(R u44 Z2256 44),(R (R Z5434 u91 91) u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u55 Z3231 55),Z5987,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨Z586,Z4379,(R (R Z7299 u16 16) u80 80),Z586⟩,⟨(R u1 Z1675 1),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),(R Z5549 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R (R Z6236 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),Z4623,Z7637,(R u65 Z847 65)⟩,⟨(R u44 Z1836 44),(R Z5206 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u55 Z2723 55),Z5686,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3756,Z6444,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4119,(R (R Z6782 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z4908 u20 20) u84 84),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u56 Z2044 56),(R Z5366 u90 90),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3031 57),Z5822,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4251,Z6985,(R Z386 u80 80)⟩,⟨Z1497,(R (R Z5067 u20 20) u84 84),Z1497,Z1497⟩,⟨Z2323,(R Z5459 u91 91),Z2323,Z2323⟩,⟨(R u126 Z3306 126),Z6040,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,Z4439,Z7380,Z632⟩,⟨Z1726,(R (R Z5142 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2589,(R Z5588 u106 106),Z2589,Z2589⟩,⟨Z3568,Z6288,Z3568,Z3568⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4667,(R Z7734 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),(R Z5243 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2815 126),(R Z5715 u106 106),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3824,(R Z6495 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z6508,(R u1 Z7 1)⟩,⟨Z917,(R Z4679 u117 117),(R Z7745 u28 28),Z917⟩,⟨Z1885,(R Z5254 u117 117),Z1885,Z1885⟩,⟨(R u56 (R u55 Z2827 55) 56),(R Z5723 u107 107),(R u56 (R u55 Z2827 55) 56),(R u56 (R u55 Z2827 55) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z6791 u16 16) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4913 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2061,(R (R (R Z5373 u90 90) u106 106) u107 107),Z2061,Z2061⟩,⟨(R u121 Z3046 121),(R Z5833 u117 117),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4264 u90 90),Z7002,(R u65 Z415 65)⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,(R (R Z5465 u91 91) u106 106),Z2339,Z2339⟩,⟨Z3322,Z6058,Z3322,Z3322⟩⟩,⟨⟨Z649,(R Z4474 u106 106),(R (R Z7404 u16 16) u80 80),Z649⟩,⟨Z1741,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1741,Z1741⟩,⟨Z2602,Z5607,Z2602,Z2602⟩,⟨Z3589,(R (R Z6306 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z6562 u28 28),(R u65 Z29 65)⟩,⟨Z1049,(R (R (R Z4752 u20 20) u84 84) u90 90),Z7824,Z1049⟩,⟨Z1928,(R Z5278 u107 107),Z1928,Z1928⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z5755 u106 106) u107 107),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z290,(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z6845 u28 28),Z290⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4961 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5391 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z5865 u117 117),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z460,(R Z4306 u90 90),(R (R Z7073 u16 16) u80 80),Z460⟩,⟨Z1588,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1588,Z1588⟩,⟨Z2413,(R Z5487 u91 91),Z2413,Z2413⟩,⟨Z3375,Z6126,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u80 80),(R Z4540 u117 117),(R (R (R Z7448 u16 16) u28 28) u80 80),(R Z702 u80 80)⟩,⟨Z1790,(R (R Z5166 u20 20) u84 84),Z1790,Z1790⟩,⟨Z2642,Z5631,Z2642,Z2642⟩,⟨Z3641,Z6358,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u106 106),Z6646,(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R Z4793 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1966,(R Z5308 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2951 121),(R Z5777 u106 106),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4184 u20 20) u84 84),(R Z6922 u28 28),(R u71 Z319 71)⟩,⟨Z1359,(R (R Z5017 u106 106) u117 117),Z1359,Z1359⟩,⟨(R u44 Z2245 44),(R Z5420 u91 91),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3203 126),Z5962,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4343 u91 91),Z7207,(R Z541 u107 107)⟩,⟨Z1639,(R (R Z5110 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u44 Z2459 44),(R Z5517 u117 117),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3451,Z6184,Z3451,Z3451⟩⟩,⟨⟨(R Z754 u80 80),(R Z4587 u106 106),Z7514,(R Z754 u80 80)⟩,⟨Z1825,(R (R Z5186 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u56 Z2683 56),(R Z5665 u106 106),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3708,(R Z6412 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4084 u106 106),Z6724,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R Z4866 u106 106),Z1127,Z1127⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z5348 u90 90) u117 117),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5801 u107 107),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4218 u107 107),Z6952,(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),Z5056,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2261 44),(R Z5441 u91 91),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3256,Z6000,Z3256,Z3256⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4391,Z7327,(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z5558 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z6252,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),(R Z4636 u117 117),Z7657,(R u65 Z856 65)⟩,⟨Z1850,(R (R Z5213 u91 91) u107 107),Z1850,Z1850⟩,⟨Z2772,Z5693,Z2772,Z2772⟩,⟨Z3775,Z6462,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z6514,(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z4707,(R Z7752 u28 28),(R Z942 u20 20)⟩,⟨Z1897,Z5262,Z1897,Z1897⟩,⟨(R u55 Z2836 55),(R Z5734 u117 117),(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4132 u20 20) u84 84) u91 91),Z6806,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨Z2074,(R (R Z5377 u90 90) u106 106),Z2074,Z2074⟩,⟨(R u44 Z3079 44),Z5841,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4274 u90 90) u106 106),Z7024,(R u65 Z424 65)⟩,⟨(R Z1547 u90 90),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2346,(R (R Z5471 u91 91) u106 106),Z2346,Z2346⟩,⟨Z3327,Z6076,Z3327,Z3327⟩⟩,⟨⟨Z657,(R Z4500 u117 117),(R (R Z7418 u16 16) u80 80),Z657⟩,⟨Z1754,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1754,Z1754⟩,⟨Z2611,(R (R Z5613 u106 106) u117 117),Z2611,Z2611⟩,⟨Z3596,(R (R Z6316 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z6584,(R u65 Z33 65)⟩,⟨Z1070,(R (R (R Z4759 u20 20) u84 84) u107 107),Z1070,Z1070⟩,⟨(R Z1948 u46 46),Z5285,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2939 57),(R Z5761 u106 106),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R (R Z4160 u20 20) u84 84),Z6858,Z294⟩,⟨(R u57 Z1248 57),(R Z4975 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5396 u90 90),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3151 121) 126),Z5890,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4315 u91 91),(R (R Z7077 u16 16) u80 80),(R Z488 u106 106)⟩,⟨(R Z1600 u91 91),(R (R (R Z5094 u20 20) u84 84) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2431,(R Z5492 u91 91),Z2431,Z2431⟩,⟨Z3386,Z6136,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4555 u106 106) u107 107),(R (R Z7459 u16 16) u80 80),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),(R (R Z5171 u20 20) u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2661 u119 119),Z5637,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3647,Z6370,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,Z6656,(R u65 Z67 65)⟩,⟨Z1106,(R (R Z4804 u91 91) u107 107),Z1106,Z1106⟩,⟨Z1972,(R (R Z5315 u90 90) u91 91),Z1972,Z1972⟩,⟨(R u121 Z2955 121),(R (R Z5784 u106 106) u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4190 u90 90),Z6929,(R u71 Z324 71)⟩,⟨Z1439,(R Z5022 u107 107),Z1439,Z1439⟩,⟨(R u44 Z2249 44),(R Z5424 u91 91),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 Z3207 126),(R (R Z5970 u16 16) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z546,(R (R Z4356 u91 91) u117 117),Z7260,Z546⟩,⟨(R Z1655 u80 80),(R (R Z5116 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2502 u80 80) u108 108),Z5537,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3458,Z6200,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R Z4596 u107 107),Z7541,(R u1 Z823 1)⟩,⟨(R u44 Z1829 44),(R Z5196 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2706,(R Z5671 u106 106),Z2706,Z2706⟩,⟨Z3733,Z6422,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4092,(R (R Z6749 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z4872 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R Z5354 u90 90) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z5810 u107 107),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4227,Z6965,(R u7 Z344 7)⟩,⟨Z1475,(R (R Z5060 u20 20) u84 84),Z1475,Z1475⟩,⟨Z2310,(R (R Z5445 u91 91) u107 107),Z2310,Z2310⟩,⟨(R Z3261 u119 119),Z6010,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z609,(R Z4408 u117 117),Z7338,Z609⟩,⟨(R u65 Z1701 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z5565,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6268,Z3545,Z3545⟩⟩,⟨⟨Z881,Z4651,(R Z7695 u28 28),Z881⟩,⟨Z1857,(R Z5221 u91 91),Z1857,Z1857⟩,⟨(R u62 Z2781 62),Z5701,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,Z6472,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z6526,(R u65 Z21 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4720 u117 117),Z7769,(R (R Z967 u84 84) u91 91)⟩,⟨Z1908,(R (R Z5268 u106 106) u107 107),Z1908,Z1908⟩,⟨(R u56 (R u55 Z2881 55) 56),Z5742,(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩⟩,⟨⟨Z267,(R (R Z4139 u20 20) u84 84),Z6831,Z267⟩,⟨(R Z1203 u20 20),Z4931,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2081 u120 120),(R (R Z5382 u90 90) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3106,(R Z5848 u117 117),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4280 u90 90) u107 107),Z7041,(R u65 Z431 65)⟩,⟨Z1560,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1560,Z1560⟩,⟨(R u126 Z2384 126),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,Z6084,Z3335,Z3335⟩⟩,⟨⟨Z683,(R Z4516 u106 106),(R (R (R Z7434 u16 16) u28 28) u80 80),Z683⟩,⟨Z1761,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1761,Z1761⟩,⟨(R u55 Z2619 55),(R Z5618 u107 107),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3615,(R (R Z6324 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3978 u20 20) u84 84),Z6602,(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1953,Z5291,Z1953,Z1953⟩,⟨(R u57 Z2943 57),(R Z5767 u106 106),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z298,(R (R Z4168 u20 20) u84 84),Z6866,Z298⟩,⟨Z1296,Z4989,Z1296,Z1296⟩,⟨(R u44 Z2195 44),(R Z5402 u90 90),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z5906,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4332 u91 91) u106 106),Z7126,(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1604 u91 91),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2443,(R Z5502 u91 91),Z2443,Z2443⟩,⟨Z3422,Z6152,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R Z4562 u106 106),(R (R Z7466 u16 16) u80 80),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),(R (R Z5176 u20 20) u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2665 u119 119),(R Z5643 u117 117),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3671,Z6380,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4052 u20 20) u84 84),Z6680,(R u65 Z71 65)⟩,⟨Z1115,Z4837,Z1115,Z1115⟩,⟨Z1976,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1976,Z1976⟩,⟨(R u121 Z2959 121),(R Z5790 u107 107),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4199,(R (R Z6934 u16 16) u80 80),(R u71 Z328 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5028 u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2253 44),(R Z5429 u91 91),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3211,Z5980,Z3211,Z3211⟩⟩,⟨⟨(R u44 Z561 44),(R Z4368 u91 91),(R (R Z7294 u16 16) u80 80),(R u44 Z561 44)⟩,⟨(R u1 Z1663 1),(R (R Z5120 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z5543 u106 106),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3495,Z6216,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R Z4619 u107 107),Z7603,(R u65 Z840 65)⟩,⟨(R u44 Z1833 44),(R Z5201 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5678 u107 107),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3739,Z6432,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z185,(R Z4107 u117 117),Z6761,Z185⟩,⟨(R u7 Z1143 7),(R (R Z4904 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2024 u119 119),(R Z5362 u90 90),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z3022 57),Z5817,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4238 u117 117),Z6975,(R u71 Z366 71)⟩,⟨Z1490,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1490,Z1490⟩,⟨(R Z2319 u46 46),(R (R Z5455 u91 91) u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3294 126),Z6022,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z628,(R Z4431 u106 106),(R Z7359 u28 28),Z628⟩,⟨Z1712,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1712,Z1712⟩,⟨Z2582,(R Z5582 u117 117),Z2582,Z2582⟩,⟨Z3563,Z6276,Z3563,Z3563⟩⟩,⟨⟨(R Z887 u20 20),(R Z4660 u117 117),Z7718,(R Z887 u20 20)⟩,⟨(R Z1866 u108 108),(R Z5237 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2789 62),(R Z5710 u106 106),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3806,Z6486,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R Z6548 u28 28),(R u65 Z25 65)⟩,⟨Z1032,(R Z4742 u107 107),Z7798,Z1032⟩,⟨(R Z1922 u117 117),(R (R Z5273 u106 106) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 (R u55 Z2888 55) 56),(R Z5749 u117 117),(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨Z271,(R (R Z4146 u20 20) u84 84),(R Z6839 u28 28),Z271⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4943 u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u108 108),(R Z5858 u117 117),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z452,(R Z4288 u90 90),(R (R Z7068 u16 16) u80 80),Z452⟩,⟨Z1579,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1579,Z1579⟩,⟨Z2401,(R Z5482 u91 91),Z2401,Z2401⟩,⟨Z3353,(R (R Z6112 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z695,Z4527,(R (R Z7442 u16 16) u80 80),Z695⟩,⟨Z1765,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u55 Z2626 55),(R Z5624 u107 107),(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3619,(R (R Z6340 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3992 u91 91),Z6632,(R u1 Z42 1)⟩,⟨Z1082,(R Z4775 u107 107),Z1082,Z1082⟩,⟨Z1960,Z5297,Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z5772 u106 106),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z6881,(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),(R (R Z5012 u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2206,(R (R Z5413 u90 90) u117 117),Z2206,Z2206⟩,⟨(R u126 Z3199 126),Z5930,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z515,(R Z4338 u91 91),(R (R Z7173 u16 16) u80 80),Z515⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5104 u20 20) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z5511 u106 106),Z2451,Z2451⟩,⟨Z3430,Z6172,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4574 u106 106) u117 117),(R (R Z7486 u16 16) u80 80),(R u71 Z746 71)⟩,⟨Z1821,(R (R Z5181 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u56 Z2672 56),Z5658,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3679,Z6394,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4063 u91 91),(R (R Z6716 u16 16) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R (R Z4859 u106 106) u107 107),Z1123,Z1123⟩,⟨(R u55 (R u7 Z1987 7) 55),(R (R Z5342 u90 90) u106 106),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2963 121),(R Z5795 u107 107),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4213 u106 106),(R (R Z6939 u16 16) u80 80),(R u71 Z332 71)⟩,⟨Z1459,(R Z5047 u117 117),Z1459,Z1459⟩,⟨(R u44 Z2257 44),(R Z5435 u91 91),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3234 u64 64),Z5988,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4383 u106 106),(R (R Z7300 u16 16) u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1677 1),(R (R Z5125 u20 20) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2515 57),(R Z5550 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z6240,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),Z4624,(R Z7643 u28 28),(R u65 Z849 65)⟩,⟨Z1837,(R Z5207 u90 90),Z1837,Z1837⟩,⟨(R u55 Z2731 55),Z5688,(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3759,Z6450,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4120,(R (R (R Z6783 u16 16) u28 28) u80 80),(R Z191 u84 84)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z4909 u20 20) u84 84),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u56 Z2047 56),(R Z5367 u90 90),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3032 57),(R Z5824 u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,Z4252,Z6986,Z387⟩,⟨Z1498,(R (R Z5068 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2325,(R (R Z5460 u91 91) u117 117),Z2325,Z2325⟩,⟨(R Z3315 u120 120),(R (R Z6044 u16 16) u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z635,Z4443,Z7383,Z635⟩,⟨Z1729,(R (R Z5143 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2590,(R Z5589 u107 107),Z2590,Z2590⟩,⟨Z3569,(R (R Z6294 u16 16) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4668,(R Z7738 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z5245,Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R Z5716 u106 106),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3827,Z6500,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z6509,(R u1 Z13 1)⟩,⟨Z935,Z4691,(R Z7746 u28 28),Z935⟩,⟨Z1888,Z5256,Z1888,Z1888⟩,⟨(R u56 (R u55 Z2828 55) 56),(R Z5724 u107 107),(R u56 (R u55 Z2828 55) 56),(R u56 (R u55 Z2828 55) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4127 u20 20) u84 84) u90 90),Z6794,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4914 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,(R (R Z5374 u90 90) u106 106),Z2067,Z2067⟩,⟨(R u121 Z3055 121),(R Z5834 u117 117),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u90 90),Z7003,(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,(R (R Z5466 u91 91) u106 106),Z2342,Z2342⟩,⟨Z3323,Z6060,Z3323,Z3323⟩⟩,⟨⟨Z650,(R Z4478 u107 107),(R (R Z7406 u16 16) u80 80),Z650⟩,⟨Z1744,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1744,Z1744⟩,⟨Z2607,(R (R Z5608 u106 106) u107 107),Z2607,Z2607⟩,⟨Z3591,(R (R Z6308 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z6572,(R u65 Z30 65)⟩,⟨Z1051,(R (R Z4755 u20 20) u84 84),Z7825,Z1051⟩,⟨Z1931,(R (R Z5281 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2935 57),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z291,(R (R (R Z4152 u20 20) u84 84) u106 106),Z6848,Z291⟩,⟨Z1235,(R Z4964 u91 91),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5392 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5868,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z462,(R Z4310 u90 90),(R (R Z7074 u16 16) u80 80),Z462⟩,⟨Z1589,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1589,Z1589⟩,⟨Z2427,(R Z5488 u91 91),Z2427,Z2427⟩,⟨Z3382,Z6128,Z3382,Z3382⟩⟩,⟨⟨Z703,Z4548,(R (R (R Z7451 u16 16) u28 28) u80 80),Z703⟩,⟨Z1792,(R (R Z5167 u20 20) u84 84),Z1792,Z1792⟩,⟨Z2649,Z5633,Z2649,Z2649⟩,⟨Z3642,Z6359,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4014 u107 107),Z6648,(R u65 Z64 65)⟩,⟨(R Z1102 u30 30),(R (R Z4795 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1968,(R Z5309 u117 117),Z1968,Z1968⟩,⟨(R u121 Z2952 121),(R Z5778 u106 106),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4186 u20 20) u84 84),Z6923,(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5019 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2246 44),(R (R Z5421 u91 91) u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u126 Z3204 126),Z5964,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4344 u91 91),Z7210,(R (R Z543 u91 91) u107 107)⟩,⟨Z1643,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1643,Z1643⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5519,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3454,Z6188,Z3454,Z3454⟩⟩,⟨⟨Z811,(R Z4590 u107 107),Z7515,Z811⟩,⟨(R u44 Z1826 44),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2694,(R Z5666 u106 106),Z2694,Z2694⟩,⟨Z3710,Z6416,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4087 u107 107),(R (R Z6733 u16 16) u80 80),Z141⟩,⟨Z1128,(R Z4867 u106 106),Z1128,Z1128⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5350 u90 90),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z5803 u107 107) u117 117),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4219 u107 107),Z6953,(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2262 44),(R Z5442 u91 91),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3258 u119 119),Z6002,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4399,Z7329,(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1695 65),(R (R Z5131 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z5559,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,(R Z6256 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z859,Z4644,(R Z7688 u28 28),Z859⟩,⟨Z1851,(R Z5215 u91 91),Z1851,Z1851⟩,⟨(R u62 (R u56 Z2774 56) 62),Z5696,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3776,Z6464,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z6515,(R u1 Z18 1)⟩,⟨Z943,Z4708,(R Z7754 u28 28),Z943⟩,⟨Z1898,(R Z5264 u117 117),Z1898,Z1898⟩,⟨(R u55 Z2839 55),Z5736,(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4135 u20 20) u84 84),(R Z6808 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1191 56),(R (R Z4919 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2077 u120 120),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5842,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4275 u90 90) u106 106),Z7025,(R u65 Z427 65)⟩,⟨Z1553,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1553,Z1553⟩,⟨Z2347,(R (R Z5472 u91 91) u106 106),Z2347,Z2347⟩,⟨Z3328,Z6080,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4506,(R (R (R Z7424 u16 16) u28 28) u80 80),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1757,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1757,Z1757⟩,⟨Z2612,(R Z5615 u106 106),Z2612,Z2612⟩,⟨Z3610,(R (R Z6318 u16 16) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z6592,(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R (R Z4761 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1949 u46 46),Z5287,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2940 57),(R Z5762 u106 106),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,(R (R Z4162 u20 20) u84 84),Z6860,Z295⟩,⟨(R u121 Z1279 121),Z4985,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2151 44),(R Z5398 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z5894 u16 16) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4319 u91 91),(R (R Z7079 u16 16) u80 80),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1601 u91 91),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2435,(R Z5493 u91 91),Z2435,Z2435⟩,⟨Z3388,Z6144,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4556 u106 106) u107 107),(R (R Z7461 u16 16) u80 80),(R u7 Z719 7)⟩,⟨Z1814,(R (R Z5172 u20 20) u84 84),Z1814,Z1814⟩,⟨(R Z2662 u119 119),Z5638,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3649,Z6374,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,Z6664,(R u65 Z68 65)⟩,⟨Z1108,(R Z4812 u91 91),Z1108,Z1108⟩,⟨Z1973,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1973,Z1973⟩,⟨(R u121 Z2956 121),(R (R Z5785 u106 106) u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4192 u90 90),Z6930,(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5024 u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2250 44),(R Z5425 u91 91),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3208 126),(R (R Z5972 u16 16) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,(R Z4362 u91 91),Z7262,Z548⟩,⟨(R Z1656 u80 80),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5538 u117 117),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3488,Z6202,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z827 1),(R Z4603 u107 107),Z7547,(R u1 Z827 1)⟩,⟨Z1830,(R Z5197 u90 90),Z1830,Z1830⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5672 u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3735,Z6424,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4095,Z6750,(R Z165 u20 20)⟩,⟨(R u7 Z1137 7),(R Z4874 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5355 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R (R Z5812 u107 107) u117 117),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4228,Z6968,(R u71 Z361 71)⟩,⟨Z1484,(R (R Z5061 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2313,(R (R Z5450 u91 91) u117 117),Z2313,Z2313⟩,⟨(R Z3263 u119 119),Z6012,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z615,Z4419,Z7344,Z615⟩,⟨(R u65 Z1703 65),(R (R Z5136 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z5571,Z2560,Z2560⟩,⟨Z3546,Z6269,Z3546,Z3546⟩⟩,⟨⟨Z882,Z4654,Z7699,Z882⟩,⟨Z1860,Z5227,Z1860,Z1860⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5703 u117 117),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3783,Z6475,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z6538 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4732,Z7779,(R (R Z968 u84 84) u91 91)⟩,⟨Z1919,(R Z5269 u106 106),Z1919,Z1919⟩,⟨(R u56 (R u55 Z2882 55) 56),(R Z5743 u117 117),(R u56 (R u55 Z2882 55) 56),(R u56 (R u55 Z2882 55) 56)⟩⟩,⟨⟨Z268,(R (R Z4140 u20 20) u84 84),Z6832,Z268⟩,⟨Z1210,(R Z4933 u117 117),Z1210,Z1210⟩,⟨(R Z2082 u120 120),(R (R Z5383 u90 90) u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,(R Z5849 u117 117),Z3115,Z3115⟩⟩,⟨⟨Z440,(R Z4283 u90 90),Z7044,Z440⟩,⟨Z1566,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1566,Z1566⟩,⟨(R u126 Z2388 126),(R (R Z5479 u91 91) u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z6094,Z3341,Z3341⟩⟩,⟨⟨Z684,(R Z4519 u107 107),(R (R Z7436 u16 16) u80 80),Z684⟩,⟨(R Z1762 u106 106),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u55 Z2620 55),(R Z5619 u107 107),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3616,(R (R Z6328 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3980 u20 20) u84 84),Z6610,(R u1 Z38 1)⟩,⟨Z1076,(R (R Z4766 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1954,Z5293,Z1954,Z1954⟩,⟨(R u57 Z2944 57),(R Z5768 u106 106),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4170 u20 20) u84 84),Z6867,(R u7 Z304 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z4998 u117 117),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u44 Z2196 44),(R (R Z5404 u90 90) u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3195 126),(R Z5915 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z493,(R (R Z4334 u91 91) u107 107),(R Z7130 u28 28),Z493⟩,⟨(R Z1605 u91 91),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2448 u107 107),(R (R Z5504 u91 91) u117 117),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3425,Z6160,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4563 u106 106),(R (R Z7469 u16 16) u80 80),(R u7 Z725 7)⟩,⟨Z1818,(R (R Z5177 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2666,(R Z5648 u117 117),Z2666,Z2666⟩,⟨Z3672,Z6382,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,Z6682,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z4839 u106 106),Z1118,Z1118⟩,⟨Z1977,(R (R Z5325 u90 90) u91 91),Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R Z5791 u107 107),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R (R (R Z6936 u16 16) u28 28) u80 80),(R u71 Z329 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5032 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2254 44),(R Z5431 u91 91),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u55 Z3228 55),Z5984,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z575,Z4371,(R (R Z7295 u16 16) u80 80),Z575⟩,⟨(R u1 Z1666 1),(R (R Z5121 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z5544 u106 106),Z2507,Z2507⟩,⟨Z3498,Z6224,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4620 u107 107),Z7625,(R u65 Z843 65)⟩,⟨Z1834,(R Z5202 u90 90),Z1834,Z1834⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5683 u117 117),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3741,Z6440,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4108 u117 117),(R (R Z6764 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2030,(R (R Z5363 u90 90) u106 106),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z5819 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4240 u117 117),Z6976,(R u71 Z367 71)⟩,⟨Z1495,(R (R Z5065 u20 20) u84 84),Z1495,Z1495⟩,⟨(R Z2320 u46 46),(R Z5456 u91 91),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3302 126),Z6024,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,(R Z4434 u107 107),Z7363,Z629⟩,⟨Z1723,(R (R Z5140 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2585,(R Z5583 u117 117),Z2585,Z2585⟩,⟨Z3564,Z6284,Z3564,Z3564⟩⟩,⟨⟨Z897,Z4665,Z7724,Z897⟩,⟨(R Z1868 u108 108),Z5239,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2790 62),(R Z5712 u106 106),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3809,(R Z6493 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z6550 u28 28),(R u65 Z26 65)⟩,⟨Z1044,Z4745,Z7800,Z1044⟩,⟨(R Z1923 u117 117),(R Z5275 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2891 56),Z5752,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z285,(R (R Z4147 u20 20) u84 84),(R Z6840 u28 28),Z285⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4952 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z5388 u90 90) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3121 u108 108),(R Z5859 u117 117),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z453,(R Z4291 u90 90),(R (R Z7069 u16 16) u80 80),Z453⟩,⟨Z1581,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1581,Z1581⟩,⟨Z2402,(R Z5483 u91 91),Z2402,Z2402⟩,⟨Z3357,Z6118,Z3357,Z3357⟩⟩,⟨⟨(R Z699 u80 80),Z4528,(R (R (R Z7444 u16 16) u28 28) u80 80),(R Z699 u80 80)⟩,⟨Z1787,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1787,Z1787⟩,⟨(R u55 Z2630 55),Z5626,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3620,(R (R Z6342 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3995,Z6634,(R u1 Z43 1)⟩,⟨Z1088,Z4782,Z1088,Z1088⟩,⟨Z1961,(R Z5299 u117 117),Z1961,Z1961⟩,⟨(R u57 Z2948 57),(R Z5773 u106 106),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z6886 u16 16) u80 80),(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5013 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2207,(R (R Z5414 u90 90) u117 117),Z2207,Z2207⟩,⟨(R u126 Z3200 126),Z5942,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z519,(R Z4339 u91 91),(R (R (R Z7192 u16 16) u28 28) u80 80),Z519⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5105 u20 20) u84 84) u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R Z5512 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3443,(R (R Z6176 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4575 u106 106) u117 117),Z7505,(R u71 Z748 71)⟩,⟨Z1822,(R (R Z5182 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u56 Z2677 56),Z5661,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3689,Z6404,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,Z6717,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z4861 u106 106),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R Z5796 u107 107),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4214 u106 106),(R (R Z6940 u16 16) u80 80),(R u71 Z333 71)⟩,⟨Z1461,Z5050,Z1461,Z1461⟩,⟨(R u44 Z2258 44),(R Z5436 u91 91),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3243,(R Z5990 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4384 u106 106),(R (R Z7301 u16 16) u80 80),(R (R Z594 u80 80) u108 108)⟩,⟨(R u1 Z1678 1),(R (R Z5126 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),(R Z5551 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6244,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),Z4627,(R Z7646 u28 28),(R u65 Z851 65)⟩,⟨(R u44 Z1838 44),(R Z5208 u91 91),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u55 Z2732 55),(R Z5689 u117 117),(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3762,Z6452,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4122 u20 20) u84 84),(R (R Z6785 u16 16) u80 80),(R Z192 u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z4910 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R (R Z5369 u90 90) u117 117),Z2052,Z2052⟩,⟨(R u57 Z3033 57),Z5827,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4255 u90 90) u91 91),(R Z6993 u28 28),(R u1 Z389 1)⟩,⟨Z1499,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1499,Z1499⟩,⟨Z2332,(R Z5462 u91 91),Z2332,Z2332⟩,⟨Z3317,Z6048,Z3317,Z3317⟩⟩,⟨⟨Z641,Z4447,Z7390,Z641⟩,⟨Z1735,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1735,Z1735⟩,⟨Z2596,(R Z5594 u117 117),Z2596,Z2596⟩,⟨Z3570,(R (R Z6296 u16 16) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R Z913 u84 84),Z4670,(R Z7741 u28 28),(R Z913 u84 84)⟩,⟨Z1876,Z5247,Z1876,Z1876⟩,⟨(R u126 Z2818 126),(R Z5718 u107 107),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3828,Z6502,Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32997 ok32997)
