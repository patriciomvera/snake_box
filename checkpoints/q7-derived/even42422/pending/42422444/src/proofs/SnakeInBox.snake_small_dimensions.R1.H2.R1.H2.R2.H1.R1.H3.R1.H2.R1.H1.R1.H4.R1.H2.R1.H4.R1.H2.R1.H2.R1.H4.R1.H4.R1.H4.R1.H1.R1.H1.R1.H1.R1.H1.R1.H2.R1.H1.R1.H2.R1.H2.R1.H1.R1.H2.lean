import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277119) (lf 5903651740395191353366) (lf 90117)) (node (lf 3557072931) (lf 8486403079600620503068) (lf 3557072931) (lf 3557072931)) (node (lf 57730333745221) (lf 1008916274136907848) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1103503965503078436) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 1044936279626416164) (lf 6346382602072256233604)) (node (lf 103915728511147) (lf 9150503889449974857772) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 15301640276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 134704134553680) (lf 7449976881) (lf 7449976881))) (node (node (lf 47832447049751) (lf 864785690750451723) (lf 936853188446388286) (lf 47832447049751)) (node (lf 102266595197074) (lf 123151745450036) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426882133) (lf 137999446966280) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299961) (lf 101166075904008) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6936696433977169445004) (lf 112157300195335) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 1026943867054456886) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490649) (lf 1130531059751780372) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326221) (lf 828743704692031500) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3244363) (lf 6493992588950267789338) (lf 1597579)) (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1035937872572366920) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032777) (lf 1103496269055787046) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302667) (lf 3457393) (lf 8781442903887011250214) (lf 1302667)) (node (lf 8707709976289488486540) (lf 8412724198492798189612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827023) (lf 125351439925334) (lf 1827023) (lf 1827023)) (node (lf 974931) (lf 936856482887630916) (lf 974931) (lf 974931))) (node (node (lf 101165808402580) (lf 112159514787892) (lf 1071975470918910040) (lf 101165808402580)) (node (lf 34638576115739) (lf 1026943867054456884) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 138002668584968) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007675) (lf 936842186350477320) (lf 1007675) (lf 1007675))) (node (node (lf 6375858207) (lf 119856096428122) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 8043681238323460374586) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746396616225063072) (lf 1130491477735243802) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326231) (lf 7010456379322219577356) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 8781587012478017601562) (lf 11074117765)) (node (lf 7046750217) (lf 11543150636) (lf 7046750217) (lf 7046750217)) (node (lf 120410416439491) (lf 981896876067078220) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288176133265261609034) (lf 1130517867088445482) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5436088337) (lf 3187075) (lf 8781587019075087368230) (lf 5436088337)) (node (lf 12819243183) (lf 5771804724) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 136354072559706) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 1044949470611832912) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 112155286749195) (lf 7969930299621600002122) (lf 102814874558611)) (node (lf 12685107357) (lf 918839882200645686) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 1103473177566429196) (lf 15101305051) (lf 15101305051)) (node (lf 1941725) (lf 122058139484168) (lf 1941725) (lf 1941725))) (node (node (lf 10625756967207516225564) (lf 15435874315) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042021443) (lf 1026922976736215098) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 1130493677161185312) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 7010555458514021908492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 614411) (lf 3162463) (lf 7969741127546529169444) (lf 614411)) (node (lf 6862972516324592599178) (lf 9150449846254446313516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 136353133035596) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 1130517867491098672) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 900805692213133323) (lf 7453340386469849055280) (lf 10403111059)) (node (lf 106114751783085) (lf 109956934729780) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 15435907174) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 936825693675814920) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305635340) (lf 900825483422728203) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 5772050486) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269373598) (lf 1130534357749841932) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293443) (lf 1044946171204288520) (lf 3293443) (lf 3293443))) (node (node (lf 15101075617) (lf 10469408796) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 119859653066816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616163) (lf 1130534359092019232) (lf 61029942616163) (lf 61029942616163)) (node (lf 3375413) (lf 828752501322055700) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 7674593214670058078230) (lf 548871)) (node (lf 6778429477) (lf 112160655638556) (lf 6778429477) (lf 6778429477)) (node (lf 48933703852041) (lf 1008916274136924232) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 1130496976098770982) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3359083) (lf 8560226089090658467876) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 1008900880974118956) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 868436) (lf 6376005711) (lf 6376005711)) (node (lf 7315726417) (lf 134705074077790) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671546515) (lf 981879282806915083) (lf 936856486981271620) (lf 10671546515)) (node (lf 1387172460461588500) (lf 136347495596084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332425) (lf 137999849668616) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956185305) (lf 765703198936973320) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117414155484147122316) (lf 1117004867103031372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744801) (lf 15033172022) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 1130493676490096662) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260687) (lf 7674512144379207122956) (lf 3260687) (lf 3260687)))) (node (node (node (lf 873787397950750852) (lf 3375437) (lf 7674611231267590848538) (lf 873787397950750852)) (node (lf 88859811120685952352403462) (lf 125354795368476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1008918473160163404) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 1130525563401519142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695903) (lf 3359091) (lf 936849888703545382) (lf 1695903)) (node (lf 3288719403) (lf 1026915280154820652) (lf 3288719403) (lf 3288719403)) (node (lf 5436465229) (lf 15435874390) (lf 5436465229) (lf 5436465229)) (node (lf 1007667) (lf 1130534361507938372) (lf 1007667) (lf 1007667))) (node (node (lf 118759605141654) (lf 119856096297012) (lf 7969930293024530235454) (lf 118759605141654)) (node (lf 11585104749883086422042) (lf 1035953265466703924) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844703002650) (lf 134705744510984) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 208915397509228) (lf 882802288551657480) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14966595743) (lf 14630469643) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 102261695610938) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 1130496975293464602) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 8781343810401557757964) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 828753601639006240) (lf 13221798021)) (node (lf 7046832137) (lf 1008900880973873196) (lf 7046832137) (lf 7046832137)) (node (lf 981897982089117834) (lf 8486511192379956658252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1130531061228175402) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3416479) (lf 936849888971980842) (lf 14026940557)) (node (lf 16040452267) (lf 126450682740788) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 125359358771296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 1103503968992739416) (lf 2056371) (lf 2056371))) (node (node (lf 120409073868947) (lf 136347495350283) (lf 8560262138778398425162) (lf 120409073868947)) (node (lf 1564735) (lf 12885426230) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1103478675124649996) (lf 15101304989) (lf 15101304989)) (node (lf 17249018081) (lf 936853181466918920) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829789) (lf 1138794) (lf 10805829789) (lf 10805829789)) (node (lf 55531042086981) (lf 12483117114) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 1130500274231050272) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408169) (lf 8560172032700990390284) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1663115) (lf 3342687) (lf 828759099465662500) (lf 1663115)) (node (lf 837765199679471754) (lf 900814489246040108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 136347495612500) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960551) (lf 1130525564072607792) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161240211) (lf 1026906483658555403) (lf 7674728336952530599984) (lf 14161240211)) (node (lf 97318457409680) (lf 1035937872303685684) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486623812) (lf 134701181263908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798679) (lf 101165136265224) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 1026926274868150283) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299262110) (lf 7114227766) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 1103473178103300116) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 1071971067906097160) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 85767544553500) (lf 2886000675) (lf 2886000675)) (node (lf 13893181635) (lf 8486529200181396406336) (lf 13893181635) (lf 13893181635)) (node (lf 13208400238713586335782) (lf 1103478676735262756) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3506485) (lf 7674611227969055965204) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 999900282413105174) (lf 548899)) (node (lf 125905692565667) (lf 1026906483659030556) (lf 125905692565667) (lf 125905692565667)) (node (lf 99135754527527676485861384) (lf 13422477384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860263) (lf 101166210785318) (lf 860263) (lf 860263))) (node (node (lf 385055) (lf 3539307) (lf 6494019617145101828134) (lf 385055)) (node (lf 130304007577765) (lf 11543412780) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1117012562409111638) (lf 7449862223) (lf 7449862223)) (node (lf 1657385143260479536) (lf 1130511271360757822) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14563860629) (lf 94565113888779) (lf 1071964475802632260) (lf 14563860629)) (node (lf 65425170161703) (lf 125351037157428) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449987498056) (lf 16443179016) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9445854497302812360920) (lf 882796790993436680) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214846487) (lf 136347495596043) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 15435874358) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 1130500273559961622) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 936849887898239002) (lf 2483101701)) (node (lf 15436406946) (lf 136349911810076) (lf 15436406946) (lf 15436406946)) (node (lf 58829979639883) (lf 13690896460) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080077512) (lf 1103512761730449446) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1140957193) (lf 3252619) (lf 1071957877524906022) (lf 1140957193)) (node (lf 3154468903) (lf 126455380754476) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 8486511200076538052698) (lf 6510223437) (lf 6510223437)) (node (lf 111830139851395718072385586) (lf 1130525565817438282) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 9329000500) (lf 8560199085085080240196) (lf 50031738724379)) (node (lf 105015911211163) (lf 15435874356) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1103463281961631756) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056381) (lf 999895880608120840) (lf 2056381) (lf 2056381))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1116994970223034426) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1130507970409906202) (lf 15369789635) (lf 15369789635)) (node (lf 3490077) (lf 6272631652368769122316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3277145) (lf 936849888300892192) (lf 319495)) (node (lf 58827831877675) (lf 7527109346167288709164) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 138001058758704) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 3539325) (lf 855785096081817648) (lf 1204243)) (node (lf 1450033) (lf 918839882200645684) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 15033253984) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9224480056518695862450) (lf 1103509466953613406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 102260353220619) (lf 8560289168072744091736) (lf 8043618171440365453450)) (node (lf 35738356211743) (lf 109958276907062) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 1130507969470382092) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162371) (lf 909834881834975240) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454623) (lf 7084324429206577840156) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 8412634137495366893632) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 1130511269347491872) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244331) (lf 7674521155976508391444) (lf 3244331) (lf 3244331)))) (node (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 7674638258362913259556) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1117012562409111636) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503516619794991923246) (lf 1130531061630828592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 1116978477548142603) (lf 7969930285327948841008) (lf 46732801187861)) (node (lf 1466419) (lf 112155823800372) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 16443179131) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16645021926) (lf 882790193923571720) (lf 16645021926) (lf 16645021926))) (node (node (lf 121506572230805) (lf 1008916274136809483) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356162593) (lf 123151745466422) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1130500273425743892) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 1044957166320730120) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 1026906483658768412) (lf 15235063971) (lf 15235063971)) (node (lf 126457663258818) (lf 1116998268758081600) (lf 126457663258818) (lf 126457663258818)) (node (lf 135805726957799) (lf 1130507971080994852) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359035) (lf 936849887495585812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 6125039693076896153626) (lf 1335429)) (node (lf 1026915284114751620) (lf 119857237147676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335817) (lf 9150593976835685220424) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 1130507971215212582) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 3342703) (lf 7010555472807673069606) (lf 1187979)) (node (lf 130303739076749) (lf 11543429164) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 123152416637014) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 1130522266477199422) (lf 958563) (lf 958563))) (node (node (lf 12416458901) (lf 9328574516) (lf 1044949475108126800) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 1035947767908483124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 138001863180296) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 792726996127137800) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228112411) (lf 9329000534) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 8486367067296275890234) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8302034753247350751392) (lf 1130525562327777302) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 8560172040397571784730) (lf 4630618117)) (node (lf 2617548809) (lf 981879282806980652) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385855918090) (lf 1035940071327055948) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 138001058709546) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731785) (lf 3449251) (lf 7969876236634862157862) (lf 2214731785)) (node (lf 7449468967) (lf 105557411676212) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 125358956118106) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007251) (lf 1103500669920936016) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 1138740) (lf 8781587035567761784900) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 981886979388424246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1103469879031496716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105533) (lf 107764488110088) (lf 2105533) (lf 2105533))) (node (node (lf 1318945) (lf 125353654567012) (lf 1318945) (lf 1318945)) (node (lf 1859779) (lf 119859250413626) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 1130525562596212762) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 7674593209172499939340) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138699) (lf 3440987) (lf 6272640672762163413028) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 7379562415175108132908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124497688531386380) (lf 1035940071595622476) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 1130511270421233712) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 85765396856843) (lf 972878686393663536) (lf 10134659219)) (node (lf 4362477613) (lf 1035933474257109044) (lf 4362477613) (lf 4362477613)) (node (lf 5704933443) (lf 126459138850916) (lf 5704933443) (lf 5704933443)) (node (lf 958549) (lf 1130534363923857512) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 1026922978950807610) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 1035940071326974006) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195727) (lf 1130517865075179532) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 1044942872669356040) (lf 3227907) (lf 3227907))) (node (node (lf 106113677893777) (lf 94568469331996) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 1116998268757901376) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 1103500666699710496) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391789) (lf 6272613642368306118676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293049477) (lf 3391845) (lf 855785095276511268) (lf 95118293049477)) (node (lf 11068532859376786292748) (lf 8265060173910305767468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132676) (lf 1117015860944044116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040706222) (lf 138001461477438) (lf 16040706222) (lf 16040706222))) (node (node (lf 10537312403) (lf 94561624227851) (lf 8191327243009885143088) (lf 10537312403)) (node (lf 3691405347) (lf 1117004865827602484) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856315822162) (lf 137998104625160) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1693419988264583256) (lf 101165807435784) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914654638221) (lf 981896878281670732) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 704566) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401054597152) (lf 1130514567077117972) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 837755298235498524) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 918844282260521032) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 1103496268921569316) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 7969930269934786052116) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 828747003898052630) (lf 155653)) (node (lf 29140078338083) (lf 900805694495195164) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 109958277005384) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1130525563267301412) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 3359079) (lf 7674728330355460833316) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 126450951569492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 114361558327376) (lf 7449944145) (lf 7449944145))) (node (node (lf 10256632915856606773254) (lf 94563637493771) (lf 1044939579503476798) (lf 10256632915856606773254)) (node (lf 1387172460461703204) (lf 125351037141044) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287348809) (lf 134701180551176) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 909817289648668680) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117288054694580748428) (lf 112157300195339) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744825) (lf 1035951066443415606) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179297) (lf 1130534358286712852) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 7010429357724455305228) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3260747) (lf 828753601236353050) (lf 1335443)) (node (lf 3691307043) (lf 123155772080156) (lf 3691307043) (lf 3691307043)) (node (lf 128107668971721) (lf 126457259802696) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835916005) (lf 1130517866820010022) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 3482023) (lf 855785095410728998) (lf 1433739)) (node (lf 8707709974640019669132) (lf 1008900881645305900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958095) (lf 1117018059967332438) (lf 1958095) (lf 1958095)) (node (lf 974899) (lf 1103500669115629636) (lf 974899) (lf 974899))) (node (node (lf 118757994446996) (lf 5637570571) (lf 1071984267011932264) (lf 118757994446996)) (node (lf 34638576050203) (lf 123152416636980) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 134704670638088) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056411) (lf 972870983906312200) (lf 2056411) (lf 2056411))) (node (node (lf 10805829787) (lf 1117012562409111563) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 8486403096093294919738) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 1103472078994309146) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 7453178237092054122508) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 8560262112390119358490) (lf 13221601413)) (node (lf 3288637449) (lf 864785690750533676) (lf 3288637449) (lf 3288637449)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 1130522265135022122) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5436219409) (lf 3219847) (lf 8191327237512327004198) (lf 5436219409)) (node (lf 16040468655) (lf 119852807667764) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 8486529217773582450784) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 1103509466014089296) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 5771804683) (lf 8191291228506517274698) (lf 120407060603027)) (node (lf 12953559213) (lf 1008911876090232886) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1130494775330652172) (lf 14832853197) (lf 14832853197)) (node (lf 1941693) (lf 127555697704968) (lf 1941693) (lf 1941693))) (node (node (lf 87046201075363972919820304) (lf 136348770959466) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 9150611983537613340730) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 1130494776672829472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 882806691430170636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155211) (lf 3244383) (lf 8560036937906308562980) (lf 1155211)) (node (lf 783720904639398026) (lf 105564659515436) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323595) (lf 123151745466452) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 972874284790382640) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 918820090991050763) (lf 7969849220534656024624) (lf 12013723795)) (node (lf 106114751766673) (lf 981894675969933364) (lf 106114751766673) (lf 106114751766673)) (node (lf 119860928987282) (lf 136354877866086) (lf 119860928987282) (lf 119860928987282)) (node (lf 8121147495) (lf 101165002031112) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 105558753935371) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144299262110) (lf 119852807913526) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708908190) (lf 1130485979774369812) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3318163) (lf 972891874627551240) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624773776) (lf 864776894657511452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026930679425286276) (lf 1008911876761583680) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616103) (lf 1103473179177041956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391797) (lf 7674584206371291693076) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 7674638250666331865110) (lf 155659)) (node (lf 29140078338053) (lf 85767679016988) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 1026930672914841672) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274597) (lf 1103478676869480486) (lf 7047274597) (lf 7047274597))) (node (node (lf 253969) (lf 3391851) (lf 8781587017975575740452) (lf 253969)) (node (lf 130303739125901) (lf 1035922479140995116) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 16643981396) (lf 7449747535) (lf 7449747535)) (node (lf 7315726385) (lf 138003608961118) (lf 7315726385) (lf 7315726385))) (node (node (lf 10604437650) (lf 981879286095626284) (lf 972885284000301124) (lf 10604437650)) (node (lf 34638307680295) (lf 688180) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 138000118136840) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956185273) (lf 792724797103849480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414157133615890572) (lf 13690830859) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171377) (lf 1035953265466703926) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890961617) (lf 1130494776001740822) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293455) (lf 7969660049559096819724) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3391821) (lf 7010555466210603302938) (lf 1089541)) (node (lf 127005338427555) (lf 1035913683316555804) (lf 127005338427555) (lf 127005338427555)) (node (lf 50032947060803) (lf 1035940071327039564) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093924) (lf 1103509463195516966) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695919) (lf 3391859) (lf 972878685722574886) (lf 1695919)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 6510223439) (lf 136347495776342) (lf 6510223439) (lf 6510223439)) (node (lf 811091) (lf 1103496271471706186) (lf 811091) (lf 811091))) (node (node (lf 118759605141652) (lf 123154631229492) (lf 8560289153779092930622) (lf 118759605141652)) (node (lf 105016045559979) (lf 125351439925300) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 138004279394312) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105595) (lf 909823886718533640) (lf 2105595) (lf 2105595))) (node (node (lf 10671579287) (lf 14630871130) (lf 10671579287) (lf 10671579287)) (node (lf 6644342851) (lf 1116994970223018042) (lf 6644342851) (lf 6644342851)) (node (lf 7181459523) (lf 1130500273828397082) (lf 7181459523) (lf 7181459523)) (node (lf 3326235) (lf 6272613637970259607564) (lf 3326235) (lf 3326235)))) (node (node (node (lf 882795696851353733) (lf 3424599) (lf 7674593220167616217120) (lf 882795696851353733)) (node (lf 1333122667527847972) (lf 94565113970732) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1679437) (lf 1008918473831350348) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 1130534359763107882) (lf 893035) (lf 893035))) (node (node (lf 11879587985) (lf 3441021) (lf 7674728333653995716650) (lf 11879587985)) (node (lf 12819226791) (lf 7113982004) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 1035951066711900256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 1130525566756962392) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 1138742) (lf 8560262142076933308496) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 109956800512054) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 1130500272888872972) (lf 14832738461) (lf 14832738461)) (node (lf 17249018049) (lf 972881979022753800) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677910173) (lf 16643981323) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042021381) (lf 136351925076026) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425509) (lf 138001058627616) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457321) (lf 8191264172823892541452) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3375457) (lf 7010555471708161441828) (lf 1155085)) (node (lf 1417261) (lf 8265042159511796252716) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 704596) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 1044931878425788464) (lf 7449960527) (lf 7449960527))) (node (node (lf 7748434236364146507923) (lf 1026906486276390940) (lf 7969876242132420296752) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 109958276907060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623764) (lf 137999850315814) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 882787994900283400) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638235) (lf 12885426183) (lf 103914654638235) (lf 103914654638235)) (node (lf 105565935485086) (lf 136347495596086) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018385) (lf 1130494775867523092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 999917870841004040) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 85767678771228) (lf 11208532131) (lf 11208532131)) (node (lf 15503794371) (lf 125357211287616) (lf 15503794371) (lf 15503794371)) (node (lf 131407277777123) (lf 1130500274499485732) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522869) (lf 828759098391920660) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1044936278686892054) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1116978477548617756) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 981894677043822664) (lf 14027399365) (lf 14027399365)) (node (lf 8121032805) (lf 134702523793446) (lf 8121032805) (lf 8121032805))) (node (node (lf 647199) (lf 3211631) (lf 828755801064947750) (lf 647199)) (node (lf 103915728511117) (lf 1008900880974135340) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 14630469718) (lf 14027448523) (lf 14027448523)) (node (lf 1657385143260282928) (lf 1130514569895690302) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12416458903) (lf 1116987273641295883) (lf 936859785516154954) (lf 12416458903)) (node (lf 65425170161687) (lf 136347495612468) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691900407449987481672) (lf 12349038600) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9445854497302812360888) (lf 936839987327189000) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228128799) (lf 136348770959444) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 868406) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441441) (lf 1130507970141470742) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227925) (lf 5682272791614206427148) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 999900282681540634) (lf 4630585349)) (node (lf 15436464295) (lf 94561624293420) (lf 15436464295) (lf 15436464295)) (node (lf 58829979607107) (lf 981896874993303628) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084363) (lf 1130534359494672422) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 2214731789) (lf 3375481) (lf 7674701309857208188966) (lf 2214731789)) (node (lf 4228243499) (lf 1116987273641803820) (lf 4228243499) (lf 4228243499)) (node (lf 5436448785) (lf 1008926170412744794) (lf 5436448785) (lf 5436448785)) (node (lf 2023669) (lf 1103509465611436106) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 136347495333899) (lf 7969930296323065118788) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 136347495776308) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1130484879725854732) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105589) (lf 1044931877552914440) (lf 2105589) (lf 2105589))) (node (node (lf 14966579351) (lf 15033171979) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 12482953274) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130514567479771162) (lf 15369789603) (lf 15369789603)) (node (lf 3522845) (lf 7010501415318493364236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899020805) (lf 3342681) (lf 7674701306558673305632) (lf 4899020805)) (node (lf 90067113590792198824411146) (lf 8043618180232095678508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1026932872340865100) (lf 44535388872717) (lf 44535388872717)) (node (lf 893029) (lf 1103486374122078256) (lf 893029) (lf 893029))) (node (node (lf 1543675923) (lf 3383707) (lf 882806693846089776) (lf 1543675923)) (node (lf 3288719405) (lf 105558888153140) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1130531064717836382) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 102263910219834) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 13422362678) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 1130514566540247052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3187075) (lf 936856480001851400) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 774704903452196892) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 8486421113790339317824) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1130514567882424352) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260715) (lf 6125012668180596998164) (lf 3260715) (lf 3260715)))) (node (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 7969786163542802956324) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 14630469716) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902862) (lf 1103512762401538096) (lf 16040902862) (lf 16040902862))) (node (node (lf 46732801122309) (lf 10469212171) (lf 8191291214212866113584) (lf 46732801122309)) (node (lf 3691421747) (lf 1008918473160097844) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 138002266234954) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 936833390257324040) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 13422362635) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 125351037157430) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 134702523645972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 1035913683047727132) (lf 11476983971) (lf 11476983971)) (node (lf 15436677314) (lf 12885770304) (lf 15436677314) (lf 15436677314)) (node (lf 16040927463) (lf 1103489671851704356) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 1044936278552674324) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 6272613645666841002010) (lf 1597573)) (node (lf 125355399856260) (lf 8412724189696705167388) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638077641) (lf 123158724870216) (lf 15638077641) (lf 15638077641)) (node (lf 8121032805) (lf 1103489671985922086) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302673) (lf 3375473) (lf 7674638259462424887334) (lf 1302673)) (node (lf 6936768500368374268044) (lf 981879283881033772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695947) (lf 1117015860944044118) (lf 1695947) (lf 1695947)) (node (lf 958547) (lf 1130525565012131902) (lf 958547) (lf 958547))) (node (node (lf 14563942549) (lf 102263909990452) (lf 1071971072872398928) (lf 14563942549)) (node (lf 16711688377) (lf 119853881704500) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 138002265882632) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 101166478606344) (lf 2056315) (lf 2056315))) (node (node (lf 6375596059) (lf 136347495612427) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 864793390150582330) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191840) (lf 1103509462121775126) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227927) (lf 6125012663782550487052) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 7674755346455666966554) (lf 4630683653)) (node (lf 7046750245) (lf 1008900880973856812) (lf 7046750245) (lf 7046750245)) (node (lf 99740291233317385788735498) (lf 112157300277324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 1130507971483648042) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473609) (lf 3473785) (lf 7969930279830390702118) (lf 3288473609)) (node (lf 7449600047) (lf 109955995058228) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 126458467762266) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007219) (lf 972891876976427088) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 102263909990454) (lf 8560262135479863541828) (lf 87421711769747)) (node (lf 9224218816401005428890) (lf 102261695397942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 1130491476795719692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2007277) (lf 111063023042568) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293661) (lf 1117018061242564708) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 1008908578226700346) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 1103509462390210586) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277089) (lf 7010528436916257636364) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106507) (lf 3473755) (lf 6494001601647080685604) (lf 106507)) (node (lf 102816082665643) (lf 8265006130714777223212) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124496039062568972) (lf 126457528238156) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 1130514568956166192) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 85771235524636) (lf 999900284157935664) (lf 10403094675)) (node (lf 401453) (lf 12885426228) (lf 401453) (lf 401453)) (node (lf 5704933395) (lf 1117018059967381604) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 666609712007053320) (lf 958517) (lf 958517))) (node (node (lf 15944730714125) (lf 102263910383674) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 112157300195382) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 1103500665357533196) (lf 123710025195679) (lf 123710025195679)) (node (lf 3252619) (lf 1071964470836232200) (lf 3252619) (lf 3252619))) (node (node (lf 123705863938193) (lf 85765531271196) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 12885590080) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 1103503965234642976) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 7010483405318030360596) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112710479093893) (lf 3424613) (lf 882806693040783396) (lf 112710479093893)) (node (lf 11068532857727317475340) (lf 8412634126500250615852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8117504253868195217548) (lf 15033172052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 134703329247300) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10537312389) (lf 94567328563244) (lf 8560262124484747264048) (lf 10537312389)) (node (lf 3691405331) (lf 13690830900) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 137998641561608) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 936836688792256520) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 121506840682637) (lf 1008918473160097803) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421873) (lf 119853881704502) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212121) (lf 936830094608564244) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301))) (node (node (lf 15235113123) (lf 102265050841116) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 9150503904843137646664) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 936838890701586468) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 8191291198819703324692) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 6272631657866327261206) (lf 286725)) (node (lf 3557138469) (lf 109961632350236) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 1117002666804412488) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1103509463061299236) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 3408231) (lf 8560172045895129923620) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 94563772039212) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 15435874388) (lf 1695823) (lf 1695823)) (node (lf 7449944113) (lf 134704671424600) (lf 7449944113) (lf 7449944113))) (node (node (lf 10256777031044682629126) (lf 94567328809004) (lf 1071961177267748926) (lf 10256777031044682629126)) (node (lf 1387172460461703188) (lf 126450682986548) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769431) (lf 137999715434504) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 936838887815544840) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615939732) (lf 112159515033676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 123152416636982) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 1130488178931875862) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3293515) (lf 7674593216869081333786) (lf 1597587)) (node (lf 3691372583) (lf 1026906484061798428) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874766045380) (lf 13422641224) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108608659657) (lf 1103500667102363686) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695883) (lf 3506545) (lf 882806693175001126) (lf 1695883)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 15301640278) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 1103509465208782916) (lf 1007715) (lf 1007715))) (node (node (lf 972878685320429716) (lf 9328820276) (lf 7674728344649111994430) (lf 972878685320429716)) (node (lf 11585104751532957909034) (lf 1117015860944044084) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 50033349713947) (lf 138003205521416) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056379) (lf 101166881308680) (lf 2056379) (lf 2056379))) (node (node (lf 10805829783) (lf 1117012563684425818) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 109963645616186) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130493676758532122) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 8191048000041778364428) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 6272631663363885400096) (lf 11074183301)) (node (lf 7046832165) (lf 900814488306368556) (lf 7046832165) (lf 7046832165)) (node (lf 927853687049044106) (lf 119860458373196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261412394) (lf 1130525563669954602) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10805715085) (lf 3375485) (lf 8560262118987189125158) (lf 10805715085)) (node (lf 11745452199) (lf 123151745204276) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1026943867457142880) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 1044949471014486096) (lf 2056419) (lf 2056419))) (node (node (lf 120409073885339) (lf 125353654517814) (lf 8560226109981379395658) (lf 120409073885339)) (node (lf 12953559197) (lf 1026926274868150326) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 1103475376589717516) (lf 14832853149) (lf 14832853149)) (node (lf 1810621) (lf 130854232637448) (lf 1810621) (lf 1810621))) (node (node (lf 10625756967207516225552) (lf 868359) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505183301) (lf 125356808634426) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678058756990325784612) (lf 1130496975696117792) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260711) (lf 909828289194442764) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1269899) (lf 3277151) (lf 6494019616045590200356) (lf 1269899)) (node (lf 837765199746654346) (lf 7527172396562072010796) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082829) (lf 125351037157460) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307430383788) (lf 1130522265537675312) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14161207443) (lf 85767678558219) (lf 8191210149419573297200) (lf 14161207443)) (node (lf 864788446912544912) (lf 1008916274136809524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 46734814781461) (lf 16643981418) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 936830091722391560) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305586188) (lf 105558888153099) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565935583406) (lf 125351037141046) (lf 105565935583406) (lf 105565935583406)) (node (lf 123160269275294) (lf 1130488178797658132) (lf 123160269275294) (lf 123160269275294)) (node (lf 3416479) (lf 999913472794427400) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 900805692213346332) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 9150593972437638709312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012188368994) (lf 1130494776941264932) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424565) (lf 828753600833699860) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 882806692101259286) (lf 286739)) (node (lf 55528894341157) (lf 1026906483659014172) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 109958277021768) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274597) (lf 792724802137096230) (lf 7047274597) (lf 7047274597))) (node (node (lf 385041) (lf 3441003) (lf 8191327236412815376420) (lf 385041)) (node (lf 103915728511141) (lf 94565114216492) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 1008926169741606998) (lf 6375989323) (lf 6375989323)) (node (lf 7047094321) (lf 134705745166440) (lf 7047094321) (lf 7047094321))) (node (node (lf 10805764245) (lf 1008900883859898412) (lf 999906881764573252) (lf 10805764245)) (node (lf 34638307680279) (lf 119852807929908) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 134701985955848) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956054201) (lf 101166210138120) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302559) (lf 5772050443) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 125351439925302) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890896033) (lf 1130496975025029142) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3440973) (lf 7674638252865355120666) (lf 872488965)) (node (lf 11678310562) (lf 126454307012636) (lf 11678310562) (lf 11678310562)) (node (lf 58829040083011) (lf 112157300260940) (lf 58829040083011) (lf 58829040083011)) (node (lf 128108541542600) (lf 1044926381270302758) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 927837191354318986) (lf 3424627) (lf 999900283486847014) (lf 927837191354318986)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 868438) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 1130517869235929162) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 125351036878859) (lf 7674755369545411149892) (lf 1269787)) (node (lf 105015911276715) (lf 1117018059967332404) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439131) (lf 134706147213320) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056429) (lf 936845484885409800) (lf 2056429) (lf 2056429))) (node (node (lf 12819095707) (lf 123152416636939) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 12482936890) (lf 1614019) (lf 1614019)) (node (lf 7181459491) (lf 134702523695130) (lf 7181459491) (lf 7181459491)) (node (lf 3391773) (lf 7010483400919983849484) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3490135) (lf 7674638256163890004000) (lf 73735)) (node (lf 1333122667527831560) (lf 11543167020) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 134702523875376) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027071633) (lf 3473789) (lf 7969876238833885413418) (lf 14027071633)) (node (lf 16040452263) (lf 442420) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 126458870415456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 1103509466550960216) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 900822184887795723) (lf 8781623070961850581072) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 981894675969933366) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 134702523580428) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 999903577189629960) (lf 17248821441) (lf 17248821441))) (node (node (lf 123705863954589) (lf 16644137080) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926090784102505085681668) (lf 109964048269376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 1130507970812559392) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 7231916400593078714404) (lf 42334217805837)) (node (lf 26941055131685) (lf 8486403088396713525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1008926169741606996) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 1103509463866605616) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 85769020735499) (lf 8560172052492199690288) (lf 1220629)) (node (lf 105564995960976) (lf 1117002666804314164) (lf 105564995960976) (lf 105564995960976)) (node (lf 102762974708232082422267924) (lf 138000118751274) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 936831191234035720) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 12885426187) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844126878) (lf 688182) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018337) (lf 1103475377126588436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 1044953867785797640) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 981870486713974812) (lf 11476967587) (lf 11476967587)) (node (lf 15503843529) (lf 1035933474525855808) (lf 15503843529) (lf 15503843529)) (node (lf 15638257891) (lf 134702523777060) (lf 15638257891) (lf 15638257891)) (node (lf 3359031) (lf 7674638249566820237332) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7674728322658879438870) (lf 1138821)) (node (lf 94569074278532) (lf 10469687324) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270277) (lf 119860189937736) (lf 14564270277) (lf 14564270277)) (node (lf 7047258185) (lf 101166210834470) (lf 7047258185) (lf 7047258185))) (node (node (lf 647215) (lf 3285391) (lf 7674611237864660615206) (lf 647215)) (node (lf 130304007577741) (lf 1026915279752052780) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712335) (lf 1026943867054456918) (lf 1712335) (lf 1712335)) (node (lf 1657385142991847472) (lf 1130517868430622782) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14563942551) (lf 11543085063) (lf 972891881070067792) (lf 14563942551)) (node (lf 11437512784544503578662) (lf 704564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 16845832200) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812229816) (lf 972868784883023880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6375612447) (lf 688139) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 16643981366) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 1130514567211335702) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277077) (lf 5903633720499123699724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 8560145018799807512602) (lf 1409392645)) (node (lf 126455515504802) (lf 864785690750517292) (lf 126455515504802) (lf 126455515504802)) (node (lf 99739700883462732043010058) (lf 1008918473160179788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 1103478677137915946) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 3288473613) (lf 3408249) (lf 8560145025396877279270) (lf 3288473613)) (node (lf 7449468971) (lf 11543593004) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 123159932829786) (lf 6510223433) (lf 6510223433)) (node (lf 2056437) (lf 1130531063375659082) (lf 2056437) (lf 2056437))) (node (node (lf 85232590831888008332066826) (lf 425991) (lf 8191291225207982391364) (lf 85232590831888008332066826)) (node (lf 9224227824150620029098) (lf 868404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1130485979237498892) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105581) (lf 1071953475719790600) (lf 2105581) (lf 2105581))) (node (node (lf 14966841503) (lf 15033524320) (lf 14966841503) (lf 14966841503)) (node (lf 1663171) (lf 8265123232001670463546) (lf 1663171) (lf 1663171)) (node (lf 15504007363) (lf 1130517866014703642) (lf 15504007363) (lf 15504007363)) (node (lf 3178785) (lf 6272640659568023879692) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4899086345) (lf 3359067) (lf 7674728328156437577760) (lf 4899086345)) (node (lf 90068884478223274941366282) (lf 837764095804915756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 9150611993433217990732) (lf 59928820162573) (lf 59928820162573)) (node (lf 893005) (lf 1130507971886301232) (lf 893005) (lf 893005))) (node (node (lf 1812111379) (lf 774704900767711243) (lf 909828291610361904) (lf 1812111379)) (node (lf 4362477615) (lf 981890277923356724) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 1035953265735155812) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 1130534363252768862) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 1008908580441292858) (lf 1286173) (lf 1286173)) (node (lf 34638576148511) (lf 981896874993221686) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 1103496267310956556) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195139) (lf 972885277557686280) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 8043555121041219354652) (lf 12953329821) (lf 12953329821)) (node (lf 125907840344261) (lf 9150503900445091135552) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1103496268653133856) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 8560081973902582349860) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 918828887621337132) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1026943867054456916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 1130534360165761072) (lf 16040902830) (lf 16040902830))) (node (node (lf 10182836931262867980292) (lf 94561490010123) (lf 8560226095687728234544) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1026932871938015284) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 134705744666728) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872496543863466164312) (lf 1044919782924828680) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506572230797) (lf 112159514853452) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028256) (lf 7114244150) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457315872) (lf 138001058529300) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 85769020948508) (lf 12013854883) (lf 12013854883)) (node (lf 15436726472) (lf 136352327729216) (lf 15436726472) (lf 15436726472)) (node (lf 131407277777063) (lf 1103492970386636836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 7674728321559367811092) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 7010483408616565243930) (lf 1204363)) (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143177) (lf 9150611991234194735176) (lf 15638143177) (lf 15638143177)) (node (lf 991337) (lf 1130511269750145062) (lf 991337) (lf 991337))) (node (node (lf 1433745) (lf 3408241) (lf 7969786164642314584102) (lf 1433745)) (node (lf 8707709976289488486564) (lf 9150566939844758159404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 15033172054) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 1130531062570352702) (lf 1007735) (lf 1007735))) (node (node (lf 14564139157) (lf 105557411659787) (lf 999917876880851032) (lf 14564139157)) (node (lf 16644571321) (lf 1117012562409111604) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007624) (lf 134704133701640) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007723) (lf 855777391849848840) (lf 1007723) (lf 1007723))) (node (node (lf 4228112407) (lf 136348770959446) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545760) (lf 105565599039546) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005126304) (lf 1130531059885998102) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 7969930273233320935450) (lf 4630814725)) (node (lf 3288653833) (lf 94565113954348) (lf 3288653833) (lf 3288653833)) (node (lf 120410416455883) (lf 13690912844) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1130511270018580522) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 3506553) (lf 8191291208715307974694) (lf 5435957257)) (node (lf 11879702699) (lf 112155286749236) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1117012562409242714) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056439) (lf 1103503968455868496) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 105557411676171) (lf 8781623064364780814404) (lf 102815008792731)) (node (lf 12953559227) (lf 12482723894) (lf 12953559227) (lf 12953559227)) (node (lf 9224362949183415074970) (lf 1103472078054785036) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007261) (lf 114361557975048) (lf 2007261) (lf 2007261))) (node (node (lf 10625612834976808796176) (lf 15301640199) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 9150593969139103825978) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520133) (lf 1130534358689366042) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326241) (lf 7453250294686092181516) (lf 3326241) (lf 3326241)))) (node (node (node (lf 221195) (lf 3490139) (lf 828753601907441700) (lf 221195)) (node (lf 102815948431523) (lf 8412580083304722071596) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531337228) (lf 1117004865827848268) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 1103496269726875696) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 85771235541020) (lf 1044936280431722544) (lf 12013707411)) (node (lf 4362477613) (lf 918844280247222324) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 15301689444) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 765688905285599240) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 12482723851) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 1117004865827602486) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269373646) (lf 1130525561656688652) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260675) (lf 936859778536783880) (lf 3260675) (lf 3260675))) (node (node (lf 123708011454621) (lf 85767544537116) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026932878649893058) (lf 1116998268757917760) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074085041038983332) (lf 1130525562998865952) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457325) (lf 7453205263087864905748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552835717) (lf 3457381) (lf 936849888569327652) (lf 112711552835717)) (node (lf 11068532859376786243596) (lf 8486421102795223040044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707800064226900869260) (lf 1035953265466703956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407076245678) (lf 138002266783818) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85771907383428) (lf 837764092583575563) (lf 8781623053369664536624) (lf 85771907383428)) (node (lf 12550824099) (lf 5772050484) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 137998775795720) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956300009) (lf 747687700647411720) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 103914386137229) (lf 1008918476045942860) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421857) (lf 1117012562409111606) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212113) (lf 1130525562193559572) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260685) (lf 6272559594774731063308) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 8486367050803601473564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 112163608428616) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911075) (lf 1130517866685792292) (lf 16040911075) (lf 16040911075)) (node (lf 3162431) (lf 8560226080294565445652) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 828753600967917590) (lf 548869)) (node (lf 6778363941) (lf 918820093004709916) (lf 6778363941) (lf 6778363941)) (node (lf 57730333810761) (lf 13422461000) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266394278) (lf 1130534359360454692) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980976582794) (lf 3457383) (lf 7969930278730879074340) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 981879282807242796) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 136347495776340) (lf 5436465227) (lf 5436465227)) (node (lf 7449747505) (lf 118759604838488) (lf 7449747505) (lf 7449747505))) (node (node (lf 10256777044239291965446) (lf 94567328825388) (lf 909834889216999492) (lf 10256777044239291965446)) (node (lf 11363716796102272647188) (lf 7114227764) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882121) (lf 134701314785288) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 1044925280483049480) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414157133615939724) (lf 1117004865827602443) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744817) (lf 1117015860944044086) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 1130491477466808342) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244303) (lf 7453151215494289850380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3342667) (lf 6494019610548032061466) (lf 1597603)) (node (lf 6912663591) (lf 9150611967044938924060) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1130522264866586662) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433759) (lf 3539313) (lf 909828290939273254) (lf 1433759)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 126450951569494) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 1130531062973005892) (lf 1007699) (lf 1007699))) (node (node (lf 118759605059732) (lf 5771788299) (lf 8560199081786545356862) (lf 118759605059732)) (node (lf 11585104751532957909018) (lf 15033172020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002698) (lf 138003608223752) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007725) (lf 855780690384781320) (lf 1007725) (lf 1007725))) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 918836585679126586) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1130494776270176282) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 8559982881516640485388) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 6493992592248802672672) (lf 13221666949)) (node (lf 7046733833) (lf 918828887084285996) (lf 7046733833) (lf 7046733833)) (node (lf 981897982156300426) (lf 8412724216084984234060) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288167125515646877738) (lf 1103509463463952426) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879456909) (lf 3391869) (lf 828759099868315690) (lf 11879456909)) (node (lf 12819226795) (lf 125351036895284) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 9150612004428334268512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056403) (lf 1130534362313244752) (lf 2056403) (lf 2056403))) (node (node (lf 120409073901723) (lf 9329000502) (lf 8781587038866296668234) (lf 120409073901723)) (node (lf 12684992669) (lf 105560230330422) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1130496974353940492) (lf 15101305037) (lf 15101305037)) (node (lf 9445858999802391134396) (lf 882809985133166600) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10625756967207516209168) (lf 868363) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042054213) (lf 126456320278586) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 1103478676466827296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 936849886958714892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1400971) (lf 3318163) (lf 7010528450110397169700) (lf 1400971)) (node (lf 837764100167843978) (lf 900814489111822380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793849541) (lf 7114244180) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 999895882554654768) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1008892084880637963) (lf 8560145030894435418160) (lf 12013756563)) (node (lf 105564995961004) (lf 1026930672914726964) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972254741) (lf 137999045009434) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 765694402843820040) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397525) (lf 1008911876090232843) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935583390) (lf 126450682986550) (lf 105565935583390) (lf 105565935583390)) (node (lf 122610177917086) (lf 1103472078591655956) (lf 122610177917086) (lf 122610177917086)) (node (lf 3449251) (lf 1044949469739221000) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 918820090991263772) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 123158187999296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 1130496975964553252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 7674593213570546450452) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 936849887629803542) (lf 548883)) (node (lf 55528357404677) (lf 10469670940) (lf 55528357404677) (lf 55528357404677)) (node (lf 12101532535098593320968) (lf 1117002666804428872) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7047274569) (lf 1130500274633703462) (lf 7047274569) (lf 7047274569))) (node (node (lf 647185) (lf 3457387) (lf 8781695104366632828964) (lf 647185)) (node (lf 97318390243469) (lf 1116987273641623596) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 119853881704534) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260479568) (lf 138004682702958) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12416376981) (lf 1026915279751708683) (lf 1044942878038360132) (lf 12416376981)) (node (lf 34638307581975) (lf 123151745466420) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 138000520839176) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 855775192826560520) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846491) (lf 9329000532) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 15301640246) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345441489) (lf 1103478675795738646) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178773) (lf 8559955859918876213260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 882806692369694746) (lf 1409359877)) (node (lf 126455515504802) (lf 10469851164) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979623499) (lf 1117004865827668044) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093896) (lf 1130531060959739942) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187857) (lf 3506547) (lf 1044936279760633894) (lf 1187857)) (node (lf 7449485359) (lf 1035922479409578028) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 16643981398) (lf 5436448841) (lf 5436448841)) (node (lf 679987) (lf 1130522267282505802) (lf 679987) (lf 679987))) (node (node (lf 50029725442067) (lf 125353654517812) (lf 7969903274725300846660) (lf 50029725442067)) (node (lf 105015911276699) (lf 15301640244) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 138004682096648) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056413) (lf 972874282441244680) (lf 2056413) (lf 2056413))) (node (node (lf 14966579355) (lf 123154631311456) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 102261695627322) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 138001058578458) (lf 15504023779) (lf 15504023779)) (node (lf 3440925) (lf 7453205258689818394636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3178841) (lf 882806692772347936) (lf 188423)) (node (lf 1400875) (lf 7084387488397454164012) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 123158993305676) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 101166881923120) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027202705) (lf 3506557) (lf 7969930282029413957674) (lf 14027202705)) (node (lf 16040583343) (lf 12482723892) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1117015860944126048) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 1103512765085892696) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 102260219002891) (lf 8560289163674697580624) (lf 8043618172539944263818)) (node (lf 35738356211759) (lf 1035937872303685686) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 138001058463756) (lf 53332690034775) (lf 53332690034775)) (node (lf 141303889002688) (lf 1044939574134423560) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12953329823) (lf 774704901438930972) (lf 12953329823) (lf 12953329823)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 1103489671583268896) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195179) (lf 5903633724897170210836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 7453277329477995986980) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 900814490588217388) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 119853881704532) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833871) (lf 1044931878828441648) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801122323) (lf 85771235967004) (lf 7674755358550294872112) (lf 46732801122323)) (node (lf 105564995944592) (lf 13422362676) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308434414017740820) (lf 138000521404464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 101165404733448) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186389) (lf 918844280247222283) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 119852807929910) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 1130496974890811412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 1071975465952673800) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 1008892084880850972) (lf 12013838499) (lf 12013838499)) (node (lf 13826064578) (lf 126456722931776) (lf 13826064578) (lf 13826064578)) (node (lf 128108608643239) (lf 138001058660388) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408183) (lf 882806691967041556) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7969930271034297679894) (lf 1204357)) (node (lf 125355869642914) (lf 981870487788011548) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012101) (lf 1008916274808094792) (lf 15638012101) (lf 15638012101)) (node (lf 860261) (lf 138001058676774) (lf 860261) (lf 860261))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 828759099599880230) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1116987273641639980) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 1035951066443415638) (lf 14966989007) (lf 14966989007)) (node (lf 1657384043480219696) (lf 1103500668712976446) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14564139159) (lf 11543085067) (lf 999913478834339920) (lf 14564139159)) (node (lf 11437512784544503578646) (lf 1008926169741606964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272265) (lf 138001460477960) (lf 15101272265) (lf 15101272265)) (node (lf 9187586568371679461560) (lf 1044926379994693640) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080595991) (lf 123151745466379) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 8043645209526441345082) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191888) (lf 1130517865746268182) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162391) (lf 6272568601973985820684) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 7674728324857902694426) (lf 2483134469)) (node (lf 3288653861) (lf 918828887084269612) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 1026932871938097228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 1130500274902138922) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5435957261) (lf 3424633) (lf 7674728331454972461094) (lf 5435957261)) (node (lf 4228243495) (lf 136350985551916) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 1026940568922259546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 1130534361910591562) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897477251082) (lf 425995) (lf 8560226106682844512324) (lf 85232590957989897477251082)) (node (lf 9224227824150620029082) (lf 16643981364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1130488178260787212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105565) (lf 104465953177608) (lf 2105565) (lf 2105565))) (node (node (lf 8191210140627843104918) (lf 125351439925259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1728707) (lf 981886980462428218) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 1130522264061280282) (lf 15504007331) (lf 15504007331)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 8560172043696106668064) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 102266124582956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124497688531386436) (lf 125358016593996) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 892973) (lf 1103489672657010736) (lf 892973) (lf 892973))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 936849889374634032) (lf 1812127763)) (node (lf 4362477615) (lf 1026926274868150324) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 1103512766159634536) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 1026922976333217803) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 1008918473160097846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 936825696562053132) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3219847) (lf 999906875724562440) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 774704904928591900) (lf 15100813469) (lf 15100813469)) (node (lf 112713432342661) (lf 112163071557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041039229092) (lf 1130517866417356832) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326251) (lf 7010456383720266088468) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112710479126669) (lf 3375461) (lf 8781442902787499622436) (lf 112710479126669)) (node (lf 11068532859376786292772) (lf 8043699245025388494892) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 123152416637012) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 134702926594110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10182981046450943836164) (lf 94567328546860) (lf 8781587024572645507120) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 112157300195380) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 138004682154094) (lf 65427317907479) (lf 65427317907479)) (node (lf 1693419988264583272) (lf 765699900402040840) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223348365) (lf 112155958018059) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 136347495612470) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 1130507970007253012) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178765) (lf 5903624713299868942348) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 10469425180) (lf 15235080355) (lf 15235080355)) (node (lf 15436726466) (lf 8486421118188385828936) (lf 15436726466) (lf 15436726466)) (node (lf 16577798375) (lf 1130514568150859812) (lf 16577798375) (lf 16577798375)) (node (lf 3473723) (lf 7674755343157132083220) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335435) (lf 3195211) (lf 6272631660065350516762) (lf 1335435)) (node (lf 125355869642884) (lf 1008892085552283676) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013061) (lf 125357748158536) (lf 119311039013061) (lf 119311039013061)) (node (lf 860233) (lf 1130514568285077542) (lf 860233) (lf 860233))) (node (node (lf 1695889) (lf 3441009) (lf 8560081975002093977638) (lf 1695889)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1035953265466703958) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947))) (node (node (lf 14564139169) (lf 109955995041803) (lf 1044953873154637912) (lf 14564139169)) (node (lf 1531963) (lf 14630469684) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 114357464334344) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 882798990016725000) (lf 1007707) (lf 1007707))) (node (node (lf 6375596055) (lf 704523) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 7527172404258653405242) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397715736690848) (lf 1130534358420930582) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293463) (lf 6493947545257412608012) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 8560226083593100328986) (lf 10000375941)) (node (lf 7046832167) (lf 1116987273641361452) (lf 7046832167) (lf 7046832167)) (node (lf 120410282221763) (lf 8486484170782192386124) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 1130514568553513002) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 3539321) (lf 8560226090190170095654) (lf 3288604689)) (node (lf 11879702695) (lf 5637586996) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 14630600794) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 1130525566220091472) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 112155286749191) (lf 8560289157077627813956) (lf 120407194837147)) (node (lf 12685107373) (lf 900825483422728246) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1130493675819008012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007229) (lf 118759604551688) (lf 2007229) (lf 2007229))) (node (node (lf 10625756950164884652048) (lf 15301640203) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1103472079396962336) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 8191120057635816423436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 352267) (lf 3539291) (lf 7674593222366639472676) (lf 352267)) (node (lf 102816082649251) (lf 864785693569187884) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 13691076684) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 936845487771353136) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 837755301926486044) (lf 1071957878195994672) (lf 14161191059)) (node (lf 532529) (lf 109956800512052) (lf 532529) (lf 532529)) (node (lf 14698569923) (lf 136354743648356) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 101164465094664) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635348) (lf 12483387450) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405487) (lf 13690830902) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708908190) (lf 1103509461450686476) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3285391) (lf 972888576092618760) (lf 3285391) (lf 3285391))) (node (node (lf 15100813457) (lf 1026906483658752028) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 12885606464) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1103509462792863776) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 7674566191972782178324) (lf 3522861) (lf 3522861)))) (node (node (node (lf 112711552966797) (lf 3506533) (lf 972878685588357156) (lf 112711552966797)) (node (lf 97318390292645) (lf 918828889097732140) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1117018059967332436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 114361558278224) (lf 7449976913) (lf 7449976913))) (node (node (lf 1237015) (lf 837764098019508268) (lf 8560289146082511536176) (lf 1237015)) (node (lf 12550824083) (lf 119852807913524) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 137999044263944) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956299993) (lf 792723697592205320) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 121506572181645) (lf 1026932871938015243) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 14630469686) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1103509461987557396) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293453) (lf 6493920523659648335884) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 109956934828104) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007335) (lf 1103500666968145956) (lf 15504007335) (lf 15504007335)) (node (lf 3244351) (lf 8781587009179482718228) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p39290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1618191eb0ded4a0e2798c8ea503230c3bc51718d621ca48b888a8a4ff010404047c18f8249f646187cea4f707741d15279894249c293bc18f02b2025c03892758f0623043bb47c789261f1a939c787012d1f1e03187230f8d49a6398872b0e4a49a2938c7230acd49be8f682c724db008c134526ba47e372292ac723091e470c72d520580ca48123abc7230916124472091811c89002674780090eae49aa90fc725034e0db24eac069092602b23abd23b241e0b2c398872f0e4a1c8c90f836d045a0284054818d036a06b401381e503d6061c22492550eae37246d58d4b1bd638dc7348e5b02b2148c13889d48eaf013c92e926d24de1d5c136826f1a7d49be1578dd31aa636cc75880bf02b2124490e526d8e621cbc0c387231a8e379c6d48dc51c7e391413981590a46275292ac1b10142483c92a8d8c80130b2c8f98008a4d71cc4395872524b2069c934c3a306c9498e9318096a4cf22c43cd52658f3622c43c352638f1246ec08152618d0e348292fc63d1b29497602e805f1b51496e0208214a4af018c0bb91fea4a723043cb521d809e4872901c09724061db2004c00924670b2c11640098e621cb4165806324a20a7474787230032008c013921724b2026c054818d036a069c04280810892112c0aa80090362494a004c023242e0794398872d0596494414e805f056a495c027800924b636ac7348e5b01ae1244291863d087248cc09a47a9912a1ea292dc24304da346c3abc2b500be1c8c247863d153609543e787570f0a025c05f8da10a463772004cdeb1b4a37047018df701ae02fc00452598596486292bc7310e5a0b2c928829d0e4a0db492ac023242e009c39180a9036a06c42248d911b1236146ca8d9904da18f42918a9aa4a736346e28e371b52391471f80bf055e017406b80098922148c00452518e4a07cc134524f83ce017c23784651d523adc01e83a7002549361b781bca4971c941bf8364a4930b1c1b6524785824862922c36f06c9490e165836ca483065c081523f82d2489a3dfc8c10f7d48f646187a4a4771cc4396872505420a9403382c7246d48e6152923783da09a2411c7a50ebf230c3c24009826a1e943d487570ebe1e144118097001210d291ac1a70e4a0b041c28368a4671ea444a8822a4631ed40df521b81ae013c90d522f817e48b60de922b812e48a690187b4a44f1c94391922580ca053a900d20102b2018c6b0522386da0b041d1522181360b9290fc725034e0e041b4521d81ae025c90dc7830f0a1e1c3a987570eb61ed43d2879b037e04d42a78104a4331c941b65217835a47b290ac79711821db2909c7b72423230c3c8520f8e4a087e033821e8f8f119422347638ec61f1a445c8c91115481639287232409087e1638264842f085c00c821ea41b1c94905c38106c948260329204a40f159c76a520581c2054a901c8c10f0548060aa815702b2360c6b091ff807e02028fec723091a47ee8e18eb69d1f3a3c16582c11c6639d411e8d2e9d1f1c941b28d2f1d1e0dfc73a823d048638cc8fcd1f31c0d47de04e836ca3eb0b2c8f9c1eb0459228634887698ed222828f8c3ad07e547be00d8027042923164628728a3db1c9439187ef80ca054a3b5c4a10acd0d9e250859686cb0d9c05383648ecb0c9c3f887f30ed61d943f088b30fde0c0c37b823b062947868f087f083ef07d40fb86d0a3a30d142a591d0a3d722d43f1c8c90fc51d9e45b876710160dca8f4c6e909f1478e05585648aef1ca42bb91e3118d479e8d38028a3cb201c3f6c8d30fd9478e464886ca3c3234c3f051a9860a1f9639491a90fc91be636a86f8915b22b435851df8f5e210645c8840a3bb20f442ac8d310a9476e0ee85a09093234c42451d98e4a0cdc19c82fd04c5475e3d791d591721f928e9c54b00ee076c0c351d183b201dc0c351cf868a1d1a8e6c2c704c121be162826289a322dc45c886e898f131c04f84d0a3971b6427f84d509d147260f781ed2381471e19b91c100ce07b41638262a38b0ed42c651c380d2126c1da84488e331d2438c433b8e4a0cfc19d51c18e4a0cea8dfc09b013e157a3fec8c10ff946f61a18746a37722543ce51b9893646de1f891b58bda17dc36851b38366042a8d8c0a5005146be32991ad8dae17248d5c72910f646a645c88caa34f07bc0f886d0a34b126c1f751a380d2349c24e8448a3431c4437783f6a33f1294056519d8a8e11fa8cdc1a90abd46663a58718a32f1bbc38b5195804a03f2430c8c110c1464e2a38482a3231b7438c518f8b0e125c267518d85da462e05381e2a3131c945e4518781960e441764595858619ea2c6c0690936110a2c2c5950b1a1d1a2bec5850afa1d1a8c2cd1b0a46349a8bfc069075e45fa8c1c495082615861d683f08abb1584054855ca30306a42c384970ac545fe22f8493088545f63948373118e2324404517b8cc61b1c35c91798a960d1c3a351778a961d1a8bac71f085e193c29391738e5221548b8c8d3118945be0f98260a2db1b5437b85c322d722d443cc8c910f145a613b91678e521f7445188cca2cb1c7c217852aa2c70b3411651618daa188428786faa2bf1b5437386f8a2bb1b5437c86a30605456e32b82dd0d2d456639082f706960c9211ac1f3058a08d28abc71f0a9e137429351558caa115a8a9c2dd0cae09da37ac6d50de9313625784b51899) (ReplayFast.packedGroup 6 0x4c863c2809690470c8c04b882302654c7e05c80b11b864b346a1531d81aa034c6d392051b154c6e71b83231ca94c660338760a62f05540ac8ce71a9d4c56392806704fe099a959c04525654c4e02680b100de015c988d20b0ef54c3e06b8102a61b0c8c129530b89ba153c29453098a9e3322983c2c106d14c1605392f6a607017c1295301a3da036c0c552ff85b20de297ec0650e621cbc3918725002e0114020815102a6068c0c552fb857a09a23b0c7250ec11fce46487f2a5f3013405c8191037a040c93387b8a5ef026c17652f5818e4bca970c0cb05d94a9e41d88050f0149fe24a9251875a0fba3bfc7d510ce1dfa915cda51acb031c14782e499cf018c063828f24fd224e0ea81848ecb07842d0476183e60b14134413b8e624a9c0dc872f19ce04ec0c28a2f245635922a8c5690ab904ee3b2918919ce4a9c09d8b92829f1f5400988670ec104ee90280650e561cc496a92d7069206e41cf872306a6271c0a792e1014e02a40d78d990276362c119925125ca08b42ef8d8d1b12009c0f28b35040a112412a8d950f9e123433c88c31126367a09dd205029e4b8404d80a700ca1cac39892d525ae0d240dc839f0e5e1c8c392813b02a2062c2a8872b0e624b5496b834903720e7c979c28f05d104ee04d92051ac6019400b813b0aa228bc0ae8d35051e0202970d205029e1cac39892d525ae0d240dc839f23da008c9788d8b25c215466c4823919f9053e395873125aa4b5c1a481b9073e0e7418783130aa247b4011814f25e30afc116414f83721cc439780650e461c940a7818b0d6a1b1438d872d19d60c6c59a92e119ca37941028209156a337403f85d718be182432a92ed8dee271639488b51192231a2a8c1af014e0c3c03287230e4a15445178151004608b49158d6a8aa30c3c4e289c725aa064c0aa92ed1ad638a40698d09017206f42a887b924ce0412976c72b0e624b5496b834903720e7c1198b350db64b9418782f705a24bb466e82090c2e0c0c12592ef8fce1f2e45187caa5db1ad4362872d0bf6175a953cce70eca462496a92d706921cc439787230e561c945c98353197e27244e392a7073e36849028d87061e370c15f823324a24b9411685df1b8a3704011802703ca2cd4102815102a62ad412a818b015201fc3e784490cf2317c4618dd31bc210a4449c8930ce14a9e673876525aa4b5c398872d254e359490281a323da48fc6b180231a660c3c6ba8d6b072208b41628d711ade0a841378ab4a54f1d9496a92d703aa28bc915cb351d9703c46444ce78eca1c8c3928ce700ca036c0a891ed02ce06bc76545518e460d4c65f854f0aa248ac0e14ecb8e624b5496b872b06920e743978723063604742cd8cbf191233946568cd10a02153c7654ce78eca4b5496b83490e621cac673839b02320e7a673c76506924b5496b8cff25d636140768daf06362e4c67391890eca0bdc189830f166a33946d3830525ca1fac6d28811048e4a9a975c7310e56043c086839ca5d30b0c96352e78cf2367a972c2bf23e513462688574a5c7090c6d247658eca4622728c7310e5e029c04d81a31ca20b923b2c76517254b8603287230e4a054c0a787310e5e008c00b80db042a3946147818a90af1d4c70748079192215a3f8c41b09951d9617b871b0fe2339436a86e70eca2cd23f8c2f7166a1b6c4038bf30e361c9419387f111a61f8418d8e791b5e06b41b682cb05822cd470b8e51046e0c0a403c71b25c20bdc40352e18e362b2c17a8807864e1fc4469880725bf0b7c1b948b7917222da96ec78b012d20fe464883ea5b71b6c17a8304a5b309a471d52d586de4b548c452d78e4a2e6c96acb9306962fca969c2f506054b46749848f1d3d4b3e032872504ce099401180a723d94b360d1923ea40b06ac90252cb80ca1c8c39280db02da054292bc0c524ad4b2616792c7893219e23c8c79111861dba962cda90c7a36ca960c4d722e14a1616892c100124a1470b823d1a294b0639282cf25820db28c2d18519fd4b0e2528678a5834a1416881a724d14afe24c80aca57b0aa41558e08a577123494b52b9835a0db295bc2431bc94ad61678678a55f036c90b528585a24a149578752a56707ac10a51ff813602848ff52918db64a42958c72506360d92957c2cf0e4a4ab61b682cf015219e2955c4850cf14a4617a9290a553095404b875f0f9d1f3646087cca50b1c9452b8237047e29341b282f706362adc52086d50dce4a12953c8bf0ded4a9605480ab06d94a8e0da8566a5431c8c8e18e3ea53722c43e1529582063632946c0bb016a33e2937c237047a3412916c2371b8148363dc920b91621dc23adc7232386346a3a9ce8f055e00243929299252a1d6c3a981b1240a48346d383651b860dbc0c7810f1a1235ac026815724591d4e004875b252a3a3c3918d8b0ea606440cf8dc31c52460494f475b8e4a016402e805f1b4e38240d6926e8ea700246c5804f1d1e4a641578725012e1e0c3c387530eb61ed43cd929b1c124a349058dc2a53f1a1c711528da51a013c3928723020a0d941b781c50ad21574714854f197e470c94ec63d1c3d4a6e3928067058e09a40f68de50486342294cc723091e4a5e8e18e1ea52b02ec684528d81a2035c94652938186025a948c30323c20c9a947c8d30fe14a3690b8da6a5171c8c8e15289817e02ec68052878db6)) (q (ReplayFast.packedGroup 6 0x8f46f3924ca63b1c8c3d288c30f6e38762a881be93f70dbc392834d06ca02e40dc842d031a0134398872f1b4e386402e80d70696385c4fd8155030a04cc08e87a70f4a2eb471388b111861e6c3db810509fa06fa4fdc42d1b4e06e404d80a10e5e1cac39289fb02ae05640dd8d6b1a862efc01f811d0106389c2d0846f097e38742018ba4869b0dbc05c842d031a026c053804d069a4c7c6d3805d261e1e5c3ce88c1112a1ddc3c4932b012e4d246f280310486383c70b82e5266209ac98e8d42a69310b46d3805d06de02e404d80a705aa383c67382e51a8609ac9a0c02d26394cae95d8e29036a38641b8932b1c1d4c7e216809b014e08f498f82ed1b554c7e0c6823d0172013402e930f0f3a22543c487c5260a08e4337531d82b201ba915ce4b262a381a337c18d0152029c6f581e90562025c11492550bbe19f473a434d86de06e421687310e5e061c1a6878b00ba1cc439781b9085a061c026818d0f164c3c11c823d0f3622c43d380d702aa029c33781350266148c6f38deb1cd2093c0da931a9bcf029c9968d651c06379c0da93411be11e2e21680a7047a08e43c54d9da38636ca337c1b90cdd1e2e9158daa8cdf1cc4397842d030e029c11e8239251637dc6b28e5a869b10b40aa80b9031a01343918da700ba035c987879d0f36225445887890f4e04cc09a929700ba06342918e29036a386496a834d0862025a216c18d0152029c05087230e4a06b40d781a3085a19bc3c58d9d263e38647148dc326ca4d9c70492cf04d209ac011802702a211240aa8e1f00c24c741b8935b1c1e4d2499688951a861df4037531da6ca4c7c0de92f90f764c7444a8d6b0efa4b2c0378d42a6e3017c03092a0a6df0acc1548e54a6d34da49b6d1c31d614da605480a7091e3b54769c6030cf91e2e9b481af085a38a48fc8e0326323914096813b0152029c0508723048e08b476980270f16112476a863d1d614da621681a3035a063405480a70142013439187251b3a4c7c70c8dc325764d949b38e09259e09a41358023004e07b40a884491bca055470f806126d2230c3bc806f1a864cb49b5c2431c1d4da63c287b7012e0d3c0de5367885a04b409d80a9014e4a2c70f863d0cf238ca9b2c02d005e350c9658d6aa6c70134019840500ad4aee39192ba9d6b0aec7254d9d814e367475a91f326a31c8c8e18df6a69f4c648fc8de69d6b367405480a701421c8c1168233004e112412385fb1d69367698c812d0276029c6ce863d23f24d366f38247046617ec72451f9814e47ca728c0a723f13676053822d046607ac3018e070bf6091c76c466f885a04b409d92051b164c646c6928b1b2a18f46cf878b1b3a19bc1248d908f1702a405385f50cf919be902842d1b164c646c6812d027602a405380a10e464b9497882331b12009c12384491b3a36542fa863d1b3d10b6096813b034606bc0d69205031a029c050804d0e461c949a8866f1b0e364c6cc80b9056e4d343c5934f1ca2025c69a87830f0a00b446088c30eee1d5411c8d89262a36340f4842d02a20554037825116791e2e902866f047a3642337c1a30f1619bc05c92891b9119be3c59351025a04ec0d181af031a02a4053804d047a08e47348dc91bd619bc44a934926b54d8624891fca6b71c8c5bf5359a386374a9a4c7bb0f3a0634050804d0e461c94081810701a2153c0a88155037d1e2e053809b05da068c11c935b26a206bc0c680a9014e0284026872506de4d2415b935926c2379c701932d04d234fc0f2805b0f154d860d793151c8a4c540c680a90136029c1748679051e392c6a3849100b6025c1ad878926bf2254400535d9b8a4c546e0535b8136029c05c80b11b824bcc69d5359856e4d44096813b035e063405480a7009a19bc44a880106b54d269a8812d0276068c0d781ad031a02a405380a1009a1c8c3928dcd1be202e498a8e3b0cde22543ce87bb020606f40689348a6a304b409d81ad0152029c3919351061e08f411c8e551be24c5471d86791d3e4d5e31e9355a3863a4a914c097245207129a8c1ad240a4d449a9c23d24994d469028e511a6a00b40d78d99269a06b46c982b70346361c05c818d009a029c9a780970f0a230c3aa878311821ed43bb812d0276026c05087230e4a088c216815102aa06f4037836f04d60b92216d2050346361c05480a10e46009406880db0892004c6b18d95085a05740384e51a40a06bc6cc934d035a364c15b81a31b0e02e40c6804d014e4d3c04b878311821ed496582391b123944673534f80be016c6c6932d1a694d36391848d2697470c6ca534982aa05429a2d28b1d25493672a830f1b2139460aa81a3240a06346c48d87249a3942337c2b103d2017c3c487c5012e08a42ef866f0cfa4d129a3c0af017202c46d08d3707220a3c1775345a3fa3b529a1c72505824ae29a0c0d7032e017c191830f02664c3c99fd2670f4d48de96a8b9a8ebf004c04b875f0ea91f5643387d49bd71c946f58e3700ce48da99ec1e90f170d6c3ff88031162219c3e1878b0452025c2ef84910b2a47f299bd3371b794c560f69314a67711246fb53398156133a99bc3231c954cd62248e5a902f22c440b533383da0a82998c2a7018e4cb470482b31c324cbe1bf82eca65b018c392828304c94cae24292991c664ca61618678a64f49d404b532580820a1c991c1ed0429) (q (ReplayFast.packedGroup 6 0x4cb498a81871432056411c8d3ea4371cc439787231c3e3824291932d030e350c0ac8a189cf302a405380a10e461c942138449004e09a49504def892236140c6804d00ba025c3c488951002088c0d887232386063439183110f163a4a188c7230e361c941918bb906ba2f2429185210c7618d470f8cf306170c4418591709ae31c8c3928d711b99368631e8bb69b0b088c0d281b1069a10b405387230e4a02e405d80b1017a36846e68ddd1bc2372469d8dd7265a1f1c6e28d719ba60c8c31e8523176d088e11180a701421c946c58d711b1a09a40f682391b1135c611180a9014e4b9c111834d1b3210b46c28723251636543c5c5230ea718f465f434d844606cc6c5823d1b224d9c2168d85036a364c11c8d89262a3634191834d00ba0adc0d48d870172063402687531b3e1c8c12c87cf1186470c3c28d95091e025a3a9c7231b3e18f49a5434d814e028439281e503d209a46c6422384460d343a9878b1ae136be391848f26b11e2e18782b7085a0634054804d047a08e46f78da10f1636bc6d58da507224c549a3893d267a36a26f7c239047a0c3c3928def1b924d741918b3c9bdf08e411e830f014e19bc1918deb1bca0e445a44de59c724c546f74d71869a088c6f28dcd047a39e472a83911ae1399631e8e3a9bcb029c111834d243e026c053823d1b964cbc6e44d6b835206d46e647538ea60dbc1a682230136029c11e8d71243e35aa6b8c09b014e0bb472a48ab919222ac358475386de0d3411187531ae2026c053823d05da39a26dbc26b04a535c60d4809b014e08f46b5c2ed1b911e2e6dc81a91b411d4e96a830f26b60d241b780ff085a15340db8753085a1c8c3968b7909e6153c6db8b89238616446d9842f16be1e2c8ce4d4f8b221e5e20c84ce8ea70d2407f842d0a9a06dc9ad866f026227dc0e68b890a9e2de2337c72516790d36111842d014e1c8c6d38dc3243e06a470c8e29069a154429192968aa31c8c392935b06962ee21abc72317c10d361118dc3014e487c70c842d1b4e1c941a68e090646073c5ce434d8446370c0d48e29014e10b46d380a901421c8c3928269004e07b42248de51c3e148c5f08e1707224daa111c34d06ae088c2a8924b1c2d15461ab834d044606e405480a71c1e49a433c8752844b0eb41ef4223836a02e4216818d0152028402687230aa219bc3cb87b90f7622c444a87590f12353c11e8225044636ac734805d01ae025c009848d074a4cd26a7c0b9031a0134000823d044a39a404b848d0fff4a2c72d4797831a02e40de81c50e561c941b28731037219bc1d181b5085a08f46d58e6902ae15b46b8811d1cc919be0da924b1d1619bc11c8dee8cdf10b46d7805d017206340269315262e38e490d82b1012e12349458e7c8aa310b411e85511b5636bc1bf931e8aa3063411e80b9009a017406b930f25f21e740aa8159112a4c7c3c487c5047219bc1bf8d4f19ce37ba1abc34d017210b40c6804d0aa235ac11e83571b62395406b930f25f21e5c0aa81591182379c6a8876d00ae339c0188df086af35ac2a88239047a0d3421680a9014e1c8c1ab813b1b56369498a86791b7a19ae8e192c486af063405c82b7047206e405480a7009a1cc4391872b00ba035c98792f90f3a1e6c44a88b1263e1e243ff839f012e0d5c33c8323026248ac3358b7a9ad715440dc80ff085a06dc1a6818d014e01346d38e1901ae4c3c97992f90f36350c0aa8157116235ac3ff91ff263a382415992d986460d5a2a8c1b901fe10b40db834d0172029c02685511b4e38649798d4326a605540ab8d6b23fe4c7496c842d1b4e386470483230e621cac392839f17394d9e05480a70cf14c76996828726394d4e9798d43085a369c05c818d014e028439289fb06463824134932d03da4c7695b8e0ea5e710b46d3805d069a02e40c680a701421c940ac81bd13f61eec19188951c121df4132826b005a01ba96cc05d031a02a4053932d19ce38246f282b30646079c4fd81571ad647fc13582530cf21f3c71988c325324c824fdc0d700ba4c740994551837210b405c818d01520134398872f0e560c3c6d892d900ba035c4fd8155030e15440de839f0f7222c43ac877125e64d2602b801326570fe41d283eea5e7026c053803125e637c24fdc30f25b203fc6f3932a869b03fc392836f069a0d944fd830f0aa2379c96c932ba6564d2401680311aa237c46739352a69310b46d880d700ba06e407f81b7017202a4050804d0e5e1c8c39580570eda23043a88013074a11242ae8e930b420e9c7489331882a0fba995cde7085a36c406b805d037203fc0db80b90152028402687232656015c3b688c10ea2004c1d284490aba3a4c2b49330a657026c050802b005a00cc6a8932b1d214cc62168db100ba02e40c6804d00ae1db43b888c111621d443dc8013037e0e9c9a48e90a5b3029c050872503ca07a496c4de7837203fc21681b70e460fe49988e951bce3a442018e990afe15729a4c09b0142055c0ac8d771aa200fc995c46f0105379e05492508aa310b43928365061e06e407f81b701720634054872302aa15440df87b911621dc46f383f90aba4cc474a857f1d32100c995533187f202a41ff932ba4a23a422a8c1b9085a1c941b280ff036e1c8c2a84de78e621cbc0dc842d030e05543928365061e36c407f81b70a9a02e402680570062) (ReplayFast.packedGroup 6 0x155c6f0425784464c6467b8095025e04c40aa84f5085a4974054809b009a055c0ac8257091e4a2c6bc8d5319ce47fc6fb826b0062079c12987d111621d643b8934884af056404a812f02621c948fd92011ac2121c218842904d60a3c7638ba704ae381c92787d111621d6267bd2a1091e392a002cd7d036a088c98c9335000a18de6d7931c800b35f40da9335026205542168223263249740c6809b0142013439180970f061e143c388c1118622c43b687b50f4a1f3c40f879b1ca2470c0028de11ad6374c219863d086e095c225806d04d6021c69d4005825e04c40aa81b3036a13d42168223263249740c6804d0e461c6c0ab81591ac64b8c98784dd0aba15a40e28637000a18d431d863d1d2633cc1894005885a088c98c925d009a096496a80051bce015a31bc71b19ee3a7c8fd92d50c7e18dc1894d639ac634d46738db69ca310b4111931924ba063402680970f0e22c43cd878311821ed427a80a71c764a847288ce7269935f62168223263249740c6804d0e4a4c7c99d91f9036e4cd474782b5012e1e0c46087b51afa48749228ddca43b35f41119319263e10b48fc81b7266a3a3c15a933b24ba063439185232386374c90e8d949afb10b4111931924ba4cec0c6804d263e47e40db93351d1e0ad404b878511861f3c3918155026235f40988155085a088c98c925d09ea4cec0c6804d263e47e40db93351d1e0ad404b878511861f3c39185232386374c0ab81591af2354c67391ff04d64c5a99ac2230152029c76951f984464cec98c931f085a49740c6804d03624cbc19182b3012e4cd43c288c30f4a1f3c099800d04a609ac2168223263249740c6804d012e1e2444a880109ea026c05391f906b14cee05480a70e4619e49b09368a66b05541119319263e06c499782b3064610b492e818d009a1c8c04b87850f12230c44a87cf10024d9c99a8ed51afb37748e1815702b23ac46be8d5d0c7a47fc1358256a66b4cbc15983230e46148c8fd8359266a470c6b853358e5e1cac392815703762efc2cd8117022235d28fdc72323f54cbe3918e9b2386148c749531fa542148c722531d9c760ad474f5245a48a06f298bc42d04464c6492e825304ae079c703863d26a14be66e281571add4bce31a863b062536de6c68d351b1247fc0f38db6a5c7013408252978ade2efa8fec09b014e0ba28fcc36f05c93ad61119319085a380e09d92c51b7910ee31e843a9b5310b411193191b5206340268e029ca3088c98c8dc5085a36a40c6804d0e621cbc6a3818702b237bc7228e038366363498789fb069606f26f7c7230a4628626d7c2b31d6936ae9258e8a8f17482c41b44f5844602a405384f50f16395476980088f17088c98c84f51c6e10b46d583230152029c39187252386396c7698e7509ef18f45e4443385660c8c0078011027210cc12c44f58152029c33c8e03085a088c98c872300121e2c70184f70aae13d23abc3231739155e247855689eb10b4111931924ba00246c2818d009a025c3c48895100213d41ac875704864d3a3abc42d04460c8c8fc92e289ef088c1218e5089eb088c98c80091b0a380c216925d031a0134391929709ea36f46f09337034a06a46cf8ed501ae47f404b878511861e946f7813889eb013421682231c06002498c8d85252e1c8c96a84f50c6a18f431d855709ee36722abc7231b5e124497944f786461c943918bb91c0610b4111931924ba0634026871b012e1e2444a880106ba13dc3ab81a50aae0c4c26e8bb28eaf4c64398872d0e4a47e46e0829d04da295a2abd28b1b290c4e189830d22e113de05480a10d6a1c8c362872d0e4a1b5c6798bc523f2111c22483d30bb513d692e818d0e3637146d48ced0eae06940d480971b1a39143c28789118622543d2886525420c8606b85230c7218cc09c8557064213dc27a9170a5e706a49b65297a6321c8c3c5cd6b1b623a7c71d8e9b0f164d12701c2df044602a4053867900121cac39881b9073e0b6c98c842d0e5a1c9470192971b7a392c90f829d03d6088c973c0a704594a5e11180a9014e02843918243045a4d3c96b802703d618f499d4e038446090c70152698f06025a90fc3710646293a701d1f91be136169b782ad1c75088e05480a70cf2088a1a6c5f31ce1088e11181b1069a19ae33582b905763862335ce33056e3a7a1a6cd85044606940d8834d014e0284392866b1c66378474f8ed51c06392c13481ed0472381a701c42d1b7a01740c6804d23fa025c3c288c30f9e1e9404d8723064607a4129826b240204dc6f7c52323f519ae6c2822303620d3421687230cd638a474d8db91bde39141918e031cf3123c9b64e039bde39140f4842d1b7201740c6804d0e46025c3c288c30f9e096431e936c9bdf029c050872504d207b411c8e028cd7088c0d281b10e621c8c395866b073e37bc90f8e79252e370c70c8e1f24d2383a94bc0a7047a37ae11c8deaa4d30dc42918be0a43f10b469f4def8cd610b46f78d3f9b4e08f46d5466b885a1c8c69f813b1b4e19ac216921ba62a08e46d24d3f844606946f78d3f1b8608e49ae4d3f892236140c6804d00ba025c6f78e790f122254432878311821ddc11181a5085a029c0508725243634fc2918e3f04ca4cb413593411aa534fe11181a5031a02a404d85550ad215b42b78d3f1c861e5c7204d3f885a029c398872f0e46)))) (q (q (ReplayFast.packedGroup 6 0x14849b0819b00ba013438d872506462f2431a863b06160afc72d80bb012e1e2444a880106ba0d641b88dd31cfa0c4c08985568617365c2918eb7062238fc191814f054e4d840cd805d009a387c18580970172374c337830f1d32155a185c5231c3e1c941918bc90c7618d4679852103361c6c3c4889510020c2c1ae4311829e148c15e8e5b01461d846bb414f829e148c002872506223abc4af8d709a9f02e405d8d631ba5257e71f87250646257c05680cf1a9d3abe24a814e9d33044c73e4e1d813e0bb2188c52309e9053e6cb852326c2066c02e804d1d5a02f40a782a7012e1e2444a88011c3a38fc1888e519d260b2c1608d928623148c7568eb706220afc72843118a460c4475b4e1d9d5a3adc15e8e50829f148c6cb80050e4a053c27a8e3f1ae23ab475b87250646257c0568e1d019639463438e5a9c3b3ab4397872b0e4a167494b8dd289eb1c9427a414f8a463ab405e8d971d6e4d840cd805d000a0134392809f029e38fc15a80970f1222544008e1d06da4cba70ec5231d6e0ad4756819b06460d641b7868705da396a188c19b056a0c420a7c0a50a461c940a747d1a4161f426cbcd971a760b0c1668e691bef08f47144de786fe3a2a6e8c5df0ce9352e05d80b11a95370671b8db7847a38226cbcd3b059a0b0c29187232386364e72d8d77847a387a6b8c36d1d25358e91a8e5a9a9f396c71f83490e621cac3968725019a03246e9839f1aa60a84137921e84471cc4396872500ce099413480ad03da088a69dc4a30cf134d6001805689eb019c0a7c761029d10b6136928488530b3c1b6422381920a920dbc2c90cf1053e1348e1f03da08e46fb4005814e02a42168005016202f40a78d371b6a1f1c33c8eb4829f02a405387230e4a053c0d381a9251606dc33c822308523a6c7588ed506463682214c1b70e461c945dc8223014e02a433c81b72516053c0d381a50e460c8c6c98e9f1d2618f421492831d3110a60a781a70152001405e8223064613d474a42238152088c00280bd036e053c0d481a526321c8c6c68e451c82324c2798e43083230541f783f5075a17ec71e84051c9106de00280b1017a4a2c0a781a9034e069411193190e4a4cbc98f81b7064610a47588d351d5e13cc5d94d35829e02a400280bd251610a427a8eac8853053c0d480a70152088c33c842926324c7c0d3932f06461c9431e81cf246d13d604d8d4e84af164426741b78aae34d43e38d96829f001405d80b91b92053c9258dca829f001405c80b11a7602f46eb87c71ba6088c98c8dc526ce378431e87230e4a37340a78323074e2edc6e8842b08de2e9a0a7c005017202c469d80bd1bae1f1c6e98223263237149b38de10c7a02ec6e4808d085a49746e68d71064637740d98d8701ae053c6e081eb051e496a0a7c04d0062079c0a78258800b088c05480a70e4600148e18ed31d6900162168223263249740c680a9014e013400281b7034a069c0d487712676025c3c28789118622543d287cf103e21947698723238613d412b8d7701ae04e41918cf78ea63a4a12bcd9f04ae3a7a27ac7230e3633b471d92a11b1a39147258321197d095e06b8323027106de002842d04464c6492e818d0152029c02687230e4a06dc0da81b30ee24d9c27a91c304ae33dc3d288c30f0a36dc04b4cf7826a04dc06b83231b25095e05380a9044606d43b8842d263249740c6804d19ee095c04b44f5a6ce06dc0da80050e461c940aa84f51ac6470c6dbcd6b25a1358e0aa84f526ce029c0548223036e06d43b881b3000a10b498c925d031a026c0268723012e1e0c3c288c111861db43d287cf103e358c8e18d7701ae04e41918dcd1d26379c21d8da9800e015a6bbcd931b2a27ee219843a89eb4d9c05380a9044606dc0da8771263233dc72841b784464c640db9367014e02a43b88e8f056a13d49258e38836f4d9c11184f526760014216931924ba06340268097036e492c74789fb0e46470c2168223263249740c6804d012e1e14461881f0f0623043b680051aee10ec73e4d77815201341d2800707de0fe402b49fb84464c6471c41b78f12225443287851186207c3e787a524ba0634054809b0e4606dc4fd8137026a003c6bb83231d3e470c21d8e929aef1e2444a88650f0a230c40f92a11b8a391421a844b0aaa15a42b7856d1c82390c20c84c893f7063404d80a10e4605544fd8d631afa37348e1815702b23a4c6bb8d510c7a00fc21c844b010535f639187251ad70c8c5dc4d639bc23a7c900832304d604e4006825293f71c8c6e292f91c8a15540dd92eb17c11e363c68096800b10b4111931924ba063405480a7009a1c8c00281a5034e06a49978771263e4cec04b8789112a20049b391c30852155c191871b09ee3ac4679852123124bcc1ae44f786461c9427b45579b32148c6ca44299daa148c8fd40058446063405480a70e4635f40da81b3000a1dc42ab8d6323863b4c96883231ad627ec2144d6b9b3e123c6ca4d63a6323b4c67b47718ee20acc15a8ed31d3d1dc698c8e3b1da636ba2abc0051afa06cc2168223263249740c680a9014e013439180970f0a230c3d287cf23863b4c12b85570266003406b825924be367a2abcd7d000a095c3c188c10f6a06d40c68723064638746e642578f0e22c43cd878311821ed40da8223263238ec6d48dc4800b00149b382570853) (q (ReplayFast.packedGroup 6 0x3afc2518679059236da75fc137094639f47078eaf869a19ca754c68707c13a6e11e8e189d231a1c1884e79825e017409c800d05b6094a732c7230e4a2ee698d8bb89c4f35f472a47718cd6480474743e1847a38ca09bc12f000a1c8c1f09319057e04dc2428e650cf24d843b88311091e389c73c4771a6c204bc00292790ee139e63918ebf1d5a3b1c2b14e65890a122c2438e7d23f504de1f082bf000a1c941b6813707c20afc98c812f000a0c8433c8da11afa390a6d0ce950622033c2ab8da10159390e3918e411c4f033c7214321864235f46f24321892a390209bc3e1057e0014391813706420664915923519ef159c6f8432186420f8400282bf24310c8609b83e1000a0c8473e8cf724f23a6a6d0ce3d1d2533de98c812f000a1c8c2b387718e461c947228ed523860c8c6d08eb086430174026813707c20afc3b88097263204bc3918cf7064204dc1f082bf025e00143918e270196390e4d580ac9c4f1e2444a886507c24c6409787230e4a2ee42aa83230ade371267bc1371d5e0f8209bc3e1057e0014392836d026d33b63918725177104de09b84a11be104de1f09319094604bc3918137064338ec18891c319ed04de1f09319094618dc02e804d012e1e2444a88650f0a230c3d2812f0e461c9409b83211ad612847224321a6320174391871b0e4a2ee465f8555064615bc2b592a119da0c846e28e43022a36326f8c19903363a6a6e5c00505821c941b4837f246a372a1f0c3e109eb001492343e187c213d474a80cf025e00143918df126520c448e18e931c7a02b415e8e269c7b1c8c0338e65134137c61f084f51bcb125474a44f5800a1c8c27a84850ace1c8c6f293611cf23b526f2c485265113d66d5819900ba01341f08de5265219ac04b8789112a21943c288c3103e1e0c460876d025e1c8c3928d6b0e46470c0028e3d1be24a8415e84f49c7b3afc72280cf1ae137c60cc812f000a1c8c4d585550ad237c405682bd1c8238f41fc84ce9c7b15a4097805d1b5210d422584cc9be304b4398872f019e031c06591891bae061c6f7c1591bdd37961f0812f0e461c9424a8e2317720c8c7209315047237f2219c8c3103d0f861f080050e4610cc2b34d7180ce0af40564d3580d2111a219c4a107c3129c097805d009a1c8c2198d5d1a6a3a6c70c819b23863a4c994866b0622025c3c288c30f4a207c1f08de49abb1c8c244848726d934d621993290cd61c8c8e1805d0332013404b812f0e4a34d49958d6b0f12225443287851186207c0cc812f00ba35c269ac78511861e943c188c10eda0664097805d009a497c6ae83231a6a04e26aec72323861e2444a88650f0a230c40f8199025e01746ae8555182a15ac6f882bd09ea12c421a4df1a542390c21a8415089a38f2219c12f00ba013439180a5015612142198e9b0336470c2518e930cd60c4404b87830f0a23044618777103e37940038df11c4f1d4c71d4df18e4a257c1328d5104d6113c0394de5887610d471d844f12be35421f0c72323863a4c097805d0e5e1cb41d2800f074e04d474882410472055474e8df1082e174c0248ce708fe0f82219c485025e017402687230e4a0664251866b012e1e143c488c3112a207c43291c31d5210cc6b58d71894e1cbc391872d1aba15542568435188a4a844af847e9abb3ac4722843512be113c6ae4433809a04bc251848500ba066433580970f0a230c3d28789112a219439191c31c4e3aa41fc878711621f0c253872f0e560e94007801102720c8c1f985df045208e41a58de506ae0e4425a859d196904de3c288c30f9e1e940cc805d23f635c421981369c4f0664242805d0e461c6c6758e291c3e38cc65f85550ade15ac1908e271b853aa6391812f24be04dc65f8c1507da19a465d41378f0a230c40f87a50332121404f80a5025e01748fd8d71086a0c8c225844d089e04dc7548d6102aa010c041525f8f0623043b68da8a4bb38244af8d429b5301346d44e279b160454713525b892e02b2927d2b50621491604b9265020937363918e9523023732915c725031e0db46e6521f8e4648760348448a4030abc15c8e0ea3ff0c3c8fcc63d1675464e15f80aca31335644af8e409da70ffc25b4ec780d21c8c22483af088e1cb415f8557015a031c8c94b9b86e22e6a75ad20d03893abe15f8678869b08f4120834c9d3f027c05582e89d33129473ec2cd0cf1394624b84a51d8d379e00292709bbb02ac2b3412f825e36ae00292789b2f125c2bf85629ae3392c03387611c6608e49154d63855a0adc7074cf38e4600140a7c4a50acd04be9458d97029e3b54758812f017202ec0588ddd1cd2357491a8e9b19e6257e15e932c825f365c0a78eb1025e3a6c4af8e291b5600224afc14f12be001439282c11bce0da2097cd97029e3b54097931919e713dc722412f9b2e053c76a848f00ba066402682bb012e1e1446187cf1c5204bc722863d064607a412c412f829e38a46cb8ed5091e01740cc804d0576025c097895f847a39a2215c6ed22e104be033878511861d543c188c10eee053c02e804d0e4a0af4996826504d2357413581e5005a0c2c037842b025e004a337c8571c2d155e03485568c6b0ebc06384828aaf124c06780ac8a4308f472a43119d1e3a7a0a7c7232386053a185c02d00e5053e291814f1ca2148c1888e3f029e0a9c6cb8eb719e6) (ReplayFast.packedGroup 6 0x18d403280050e461c940a98025010e0d341fb4635801e3abc6d34447800a02e405d926b1a950c860078d3e826f4dbc6c28e36810f003c09d87230c6e04dc1889357026e021c15e8e3a826f18dc002872f0e461cb4190879d26320afc09b89fb0872129c0348447089218d48c9479d8e46470c31b866b0642001439188a7026e159c15e87230e4a0194002815301a24814007813b009a0044333881f2542387c6ca81e9061e040c3ce88950f8a19a4114481f8e461c94032800502a60344902800f02760134030848f0c7a38246c6830f02061e7444a8789012e02e40588dc5247e351a333c00f00221c8c3928065000a054c0689205009a392c76a89ab00be4d843ce88950f12025c05c80b10ccd04de398872f0e461c9409b4439801e380a190c321087202ac31b9319103e27ee007813b000a36d46de8557258910e6007832113f6004405580a50c6e001439187250cd62ce490281530046034413491c3025e125421c4b39892a36d24fdc0ab014a003c09d80050e461c9424b8e51093a36d475681530c7a008c1348e40914f003c09d8dbd1b4e486c9624321814a18dc00780050e461c94250801113f64c646d78321114d27ee00784a1002218dc33580bd0156029400287230e4a229c90281530046034413491c3025f1214007813b009a04bc02f80970f0e22c43cd89ab0c7a387c3378d94935701346cf866f1c6504be24280ab014a01340978e091b1a0184187809724ca4a52453c0bd090a02ac052800f0276013439187251b7a470c9628db3262a257c13280611b4a34dc13580970062113c93a8072903f1c8c39280a5000a0c823ffc19d1b3e36543b0c63d1b1919be18781028ccf378491f8d60826f0194913815301b604dc0564637858634ea21cc00f000a02e405880bd1bae356491f8db48643054c01192f0826f031c065818a810f003c00287230e4a36c471d8065010d04be00780050e461c946d98e3f010f49b40a94011833a06846cc92051b71003e0028723025e003c05780bb017a00440438d4b1cc2018c3e38d4f06423a3c0048e0f092a357471b863d00aa090409b8c1286430b3c95f40878022003c05c8dca8023003c05d812f0642389c097800f002210e405e8005010e0afc6f28da0810f10e470c832100220c44097800f017602c405e80871aa21f1c749863d0e4601541208c1308363a722a8c8a71022203c1bc44399b520c86097800f017602c405e80870642352c71b80630ec2383c00780bb025e1c8c02a8241026e3052190c005025e003c05e843926320afc1908e428873003c058925d017a001409780bb010e02bc3918439135602b415e800f025e1c8c02a8241182a106c7244439825e003c05d80b1017a1254043c7230e4a398474a8d6b2311004600780bd017602bc002808709324ca40088d4b1caa018c19180ad059a383c00780bb025e1c8c392805504822e8409bc41b1ce1021e00780bd016202ec7308e951b524622007c137001e021c21c8e8f0012088c11e92988873021c00784852569021e09787230e4a021c6b5843888770dc45cb4439801e10e439191c325a110e60078439059a4aaa21cc00524f210e46fb8b388873003c59c823d257510a61378a5286af15441ab4087801e04dc002808726c2088c1f0848f24f21c8c9b643e19c96019c3b083e08447495473a4087801e021c950848d19e63912043c485036d00467308e370592088a007c1370cce003c21480090cdd003e3338637026e04bc02e804d0e461ffc4fd93191b0a025c3c288c30f4a1f3c40f8ebf19ee35f474a831123863a4c71e863d087610e40078011089604d412a815504d609bc6a880c9010d36a63928723025e35aa67bcebf0c6e199c4fd9319025e392c720832117721a147244bb9883617ec1fa49fb8cce33dc4fd8e9b025e1c8c3928323176e4a2c11e929d1c6527ee31b87ff00ba013467b866b012e1e2444a8865026e04bc00289fb1c6638246d58e23092a2ee471449fb847a199a3ffc199031e37346f847538896132a333c637026e04bc00287231cc227ec3338e750ffe12546ae87531c6d357616382228ccf27ec1a48637026e39843338499249d27ee31b81371cc204bc02e804d1caa066459c8e750576025c3c28789118622543d287cf103e21943ff8d5d263227ec71b4d5d892a395473a8199025e00146f38e691c4e38dc5dcc555044615a404e8723197e125436286bd099e19a420d860719752ce631b81371cc2126409787230e4a06dc5dc46378c6e122c2438d5d19e647ea3b8c323061e2ce231bc4290c6e3a3c34387708cdf08f43374771826e10a431b80091d1e1dc402e8005009a383c6d48097033649e47344da9800a1c943c288c3103e36a49248e369b531c8c8e18e5b025e017431e843b08720e9c12084af1cb239c420b8c128c6f36a434384291cca4c6431b805d009a36a47488199012e1e1446187cf0f4a04b46f54e659b5210a47544deb9c964cdc73c4da9826e10a409787231caa39d473291c31cb637ac6f38e690332017402682bb012e1e2444a88650f0a230c40f878311821db40978555096a12c46d484349bd704dc03387611c1e093c0558dea8853001439284291d7f33dc6dbc4a31cf933de0028723094633dc25181371b6e3abc70c4db780ba013475f82ad012e1e1446187cf0f4a36dc1918e789b6f))) (q (ReplayFast.packedGroup 6 0x4612214c0051a1e346c398872f0e461cb439282a119f210a4137918114aa294c23f84488a4b10e40a780cb057e14941764633834a02b2292c0050722345227bc5f50ce910ee0a780052632342a21cc0051a2e1cac3988439073e053c98c87250876396c6e98e3f06e21d5a21dc14f08721cac398839f26320014687843b1d321f3a21cc0051a2e001468d8439029e4c640028d2f09ee342a21cc439029e0afc9614439800a345c40f8312829f053c132c00519fd053e0a7879484a70b2433e414f8872053c129872304ca46042924447a302111a292c521114e111e002926084cb0994189c0051a35099613280050f3a349a008c0050022342a132c72b08721cc41cd8253022626aa129c14f0872358c398872b073e094c1328e1f1cb6374c0288371017e2e7475881b313f63652132c253014e0284395873108720e7c0a78725088e15340d9863504ca294414383131b8648b46e4431386ae149438d866706e24b5c3b086390c661e946758d8b06262d223d2c23716920c3c6c44761974238ca333c3570a4a1c947078cef249a2d2496a9175167a0d5c09889f700fe2d7a31ac72b0e620e7c6b187250c6a1d846e18dc51bc2361c18786668ec30d5c0cc805d06e202fc96b84310ec2013c04b8789112a20043d2863d1c1227ee1878b488f4b06647198e4b061e4b6231ac7250c6a4c6c91b44478e561cc421c839f17361e92129c72b0e6210e41cf814f1ac61c8c2238e1f1cb63adc6e9805106e202fc1298b9d1d622edc6e987310e5e354c0c389fa973b374c0cc805d0e461c949b0809717c22e743c1813111822ce63da81bc888f10e40a78447114e2e6c59c8723176a159c7198497253d2ed63918bb5176f159c03387250156125c13282870d0e08dc6fe4bb58e46159c0338725015609941438ba1846e381a5cdc72b0e6210e41cf80050e4634048c2837117c12ce63918ddd14a3019c398872d0e4a48e413244478e561cc421c839f029e1f3c22349fb82b227fa3e7c0050e4a34bc6858d010c7a0c8c5cd44478e4a18d498d8bc8829f10e40a7806705921c9413481ed114e00149378d08829f4d9c002814f1a35094e71f83231cb61cc4395839f1ba60dc43928b9c829f053c3e783210e46460421c8005088e46140898252885300143918725230a10a467c48a7800a343a3e7c14f09321c8c2b387ce8fff1e2404b47cf8e561cc421c839f08751e96734879d8a460d5a21dc0050e461c946858d0f1a024614191843a829f10e40a7466b890e4a4a224c42f14a1094e398872b07360d5a0a7cd63033201740028d091a42342c68780510186121c19181e9012e1e1446187a50f9e094c135826f04da33e468280630082053c92b80c519f6020406a81550265053e1918723029e1e7221cc00519fe001468b80051a361ffc33584390e621cbc45389fb0352112498a895f030e017400287231a1233f46978d011a0a33e4028830f091e00dc0ac80b313ea49dc21789ec8893229c3ff844893f7229c4d5c0050e46342467e9185061e2dfa453c439034a06cc40fc0050e621cbc8c28d271a0235f4685895f030e37bc67c47ffa6ce10e23e2c5170b411e76395872f0b3a00143918725230a349c6908d010ade2ed23cac0051a2d199e19191f8889300142248d0a8a4300146974439800a33fc0028d1700ba199c392843900ce0af4132826b12be4c540cc876b0a411dc63348b928a4300142908d1a8ed7033c24a80ac8a430014697848f1a120144290466f819e496a333c43909460af433c46378046042a290c0051a1234846828cf9056e00dc22780b709eb4c9c0394449864600143928d0919fa47fc6974447800a1c8c3928d0919fa345c8c2877088730c8431b8e03000a1c8c3928d171a3634bc191863d176e49e48c2434d800a34040608d208643001468543118a463a2a111c2c305d90046191918519d9003e44a8794800b0044007800524b1003e0078069000a1c8c392831102a6009422480ab0641003e00880050e4a490c007813b0446004419082c7059e18d47478dc10c7a35da190c725000a0db400843118642088e27a8010810f0b041b640118e4600449aa800f002236c4391872500ca00140a980230276021c70c93191c7618f48b18310810f021c29080118e46470c007813b069a004498c8439240a1ffc1a68011263210e4391872500ca00140a980db004a008c04384471b5e01341118d791c7e00bc02f8667012e12149b085671d61199e026878311821db43334223869a004498c84390e461c94032800502a6036c0128023010e111c007813b0c6a36bc02680610446025c242848d091e481a111c00f02764c64026878311821db4111863d1ade00bc333c05707f208b41f0c0ab07dd088e3c188c10eda01346c1802f00ae09241fc8ed9025f17ec1f94011801e0014391812f0ed60042097c0871b260d3433580870642019490284470e461c940028153004603440978667049e19bc111848f07c119be967826b00c21c8c3928065000a054c068922702aa111c902804d012e1e0c3c388c111621ddc3cd866f047a4d940378d43050e4ada337c04d1b2219bc7074667903e379c33347618ec2367a31ace5b1c6e18f473a412f8e4a02ac134812e869b128c73e8087094618d403280050e461c940a98025069a383c1fb85f3049238ba1a6c0870946) (q (ReplayFast.packedGroup 6 0x8768d3821c97731d743f04bb7892a0fda14fc4a301590a6e14f874305352ed61d6841707c5213627c884d0d612e8601180fc973b0eb41f14b9b8e52203c1ba43b387660ec43684b9780820a6423b808494a7066c40e49fb859e0daa4d5c8af10e215ca4afc831115d234e26b83c309d1234626781830995233e00d919489eb016c27a48cd816649da465c3b52371232602f930c918f02f476948c380b64c4a460c6dd234122e639291c69163032c8c6430b80b60c2a456c721252122a600291849147011410a48578012215a44cc7232345015e02680568c8b1c7432246478e3a191a321c71d0c85190638e86408a4f1c7c29345c58dae17122e3c6d70b8d04ce02e813280e7016c039425580be095209ac05d026904e602e813880df016c037443780c210da114c051045104160278104820f013c0834103809e040a21ac061086901c602d8070912f12c48aa43078db60c1a182c6db06090c2636d830889db1b6427644f18db213c2277c6d909dd13ae36c84ea86071b6c181425980be096237bc6d50ded0c9639083248a571c7c29545298e3e14a2194c72106510c9e39083268df71b5437d44e98db213a22e4c6d70b91170636b85c08b871b5c2e14895917222b2425c8b9109521ee45c887a90e72324454482b919220aa3ecc8c90fb11eb646487ac8eb322c43ac479391621e4a40ec8c124d11d4646087509023230440e480f9022203a3fdc8110ff51fae40887ea8fbf20443ef47b390221eca438c87310e12176439885c909b21cc426484590e62112418c87310611ec643987b0911f228c44748879146221a417c8a3105d206e451881a90fb228c43e475d91a61d72444c8d31111220e4698882900b201444c4869900a21a2429c80510a520ee402883a9033201440c486790ce225a432c89510c9214644a88508f7722543dd475591861d5240ac8c310291ca64688728915f233c39448a9918e1ca2437c8cd0e51209e46587288d6322bc358475d91521ac2009c75d00251d663ac80128eab1d5400947518ea2004a40fc0d7009e490231ac18f0c69200e24a8bb890031b6c96947dd8e3e4c2a3e7c06710dd1f0e03391cc8e331b7438c47a58dba465a3d1c6dd23311e76066918e888701a4221408980c60222042c0630109175e36f85d6888b01a4222426980ce09a2130c06704c1098e03382628f37019c8b7426780ce099a19bc725066d1c4636e87108a731c8c29c453b8e4614ea29ec7230a7914de39185368107018c041408180c602022eac6df0ba9177636f85dc8bb31b7c2ec45db8dbe176a389c6dd0e251c5e36e87168e2b1b7438a43398e4a0ce219ac72506690536032814c829701940a5415180ca054229fc7230a7d04de21381368eb700143ad4795876a46923c4c0051a4d1e1e0028d248f0b00146904783800a34623bcc0051a111d860028d048eaf0014680467d800a33f2335c00519f1199e0028d2a8c73197c3a3463580ba03540ab81328a4b1f9c224c8a30fb9060e23985848303060c3a28180888f198c14e43a1874205640ab8f8687433ebc0ad8fdc8733198c23c435783320144187930e869b06a42b2431190ce200a09dc3a10e720e6209bc01126860044160872506da04ec9078061246a06340d881b5262a257c1358005026e33f209dc34d02760044160924b0e4632fc008872506da06d4188434d8022492c160872506da02a471c863d0cf23a3a0a7c805104d04de0028cff1a0246146828cf901ae00dc0ac80b300de04d43bb809791821e8a008c14f0022001409b8d1b1a2e01840d1922702ce055491f9205000a1c8c6878cfd251a33e467d82ad009e067401a834d00de1de446187850cd6025c690848d2302349a1a6c00504d609bc9678d0a826f001468b80051a36053c1a69319026e1cac398839f06ae004221dc02304590d5e0309205000a343c9448cfd1a02013c0ce8371087633ec0698447035e349c24680970f061e1c46088b10f6a1e6c0e281050a9e0d5a223c005240a33f402780610e46489c0aa81bd0f7622543c48097090a12342b38d26887700146858d0f0e621cb49658cf9054209bc531434d800a345c0028d1b00221cac398814f073e0d5c096813b086201846b19205069a019400287230e4a3424687928919fa3404187819d06e2025c3c18787118222c43da879b087633ec06d815102aa06f221dc0d3020510a61518153818e0bb20a7c011025a04ec0a79319000a346c6858db70c7a34ba0a7c01100ca1c8c392814f0346054c01184290e4a4bea214c011029e001468b81a3247e04b409d9205085210e60028d1488530e441ab80050e5e1cb46848d1b19fa342c187842f0c7a2d7c69792e908fd053e3ca814f00210d3602780511b15053e096813b240a019400287231a12346c6808cfd00a20adc0308193061e053c697848f0c7a342c967931512be09ac6828cf9016600dc27a842f16fd053e0308051000a1c9416192e91a420d3424380970f0e22c43e1814f045207940f482691a15053e1618dd0802309943ca843b0646149421c814f2632001439887230e5a1c9468780110852111c5cb82d914a60a740f59162888f001474c91848853053c8b18019085100460028d0f0e4634bc223801088534c6421480c500c6001468787310e461cb439282cd22c607ac682829d04da020452981cb233e) (ReplayFast.packedGroup 6 0x3f3c4bc49298e421b5497149258e421b544958921124a24a432e9292a00b419c802830f20b14ba630b85c2a5c7197439452d9885e149a7e7c4d709d53f367e68f7302b23f3a96bc4eb20430c14800c7eb108d3e66031806700ca3e6480f826f20413f4e1a2806300ce019414d82a307221d040c34f939fa60c3c7e6900102ba3e4a96ac0a1003a042a80cc54d0a5117ae2f586d09fa7018c03290191fa605747cd52d390de1da434752d19ba20a8a450c8a110dd406e437887d0b813f56031806700ca3e7480d815d1fa94b1615092c381464b0a7d6c5a71f594b0e04c82eca51b005400f821aa03b21bc3b486929fb7192c32a8984934304c44d04fad8c26170a7d0c06300ca3e849468fdb02b63eb27d0cfa120394aee32a88ae9faf1fac7eb52b9917a457a95bc651128d4aae267847ea5430bd48d4529f803a005407e49af805a015c988830a92fb25f42858974931f263c28589aea53b07541ce529980c601942a4929783ae061a94ac0a301320ba2949c50b09ae396672c8826a5233a642744fd7917e1bda7d0cfd702ba3e82946c15702b23e0a941d363242a040a93cc2bf24d949de0218084a4eb07e40fd86d0a4e31b440fd91c0a4db07ac117526b9d5e0d1c0415269813613326c9c3ad1b254996065839105c94986030848d1039497e12490aea4bb031c1418084a4b706b4198814aa4b3032c92bc1a7015949561c882e6a49f032c926c1a90159492625183f4a48f0af41745245892a132a866d0cd057a43aa867d0cf057a43c28aac65322a9490e26b8528a483184c2e4916b0ded48fe2d385c6a473113c2268f84a46f27148af523585ba45f2918c691245b1da445d522b819a03147c45227805a113c038521b8a4610d23bfc26f00de1dfc98152198c0608ba903c63d086d48060cb80d7026547fe988806ea3f721c44574cfb807633ea8fcc067058e02b23c8c40309ce1e4402b51e581a6035c7ba47918f2203da8f0c4730999473607387eea38f0eb40218477010a19841f251b9809e49128d2c19702664cfc08251a38092174c10d51a1809200a28cfc1e704e24c0a8ccc5db0cbe1984044519783564656070810a9d7f126c75f518f835a0cc472a518d8692093c19a5189852a0bbe063808485cf0bbc04e82e69017475440551858a9601fc0c5516f8c3a185c5964d599ab20e8a8b1c5190e3135666ac85a0a2ab16942e14fdd89aa13f42754faf8a3215242cd4ed98e961d1a76ac2c706d53b4e06484cc9d8f0c6c38a4ebf876a0fc275bc5c110f622321f3c6db10dd0f761ee801b07cd3ac643787690d2d3abe06480849d5b010c2348ea9875e0f7a74ec7110d7e175a74dc2f30fd60c0a74cc845115d3a563268e089d2720fc43c85c10d5613a2701c6551c053a460a281888c8b194446288890c893a2e42084e89cfb21bc447864687631b2c2eb85d500920ec41ef4e798fea475496d4e7583ba0e72738c5451cc939a643685729ccb051429c4e618b6600a272dc845117a1be272cc84109d5395616383689ca322d437c4e4b916e13ac35086f89c9312c432a84589c8b16cc2d880289c87142c27584e901da0efc0c584830372129c2bc4e4180b6017c16d82789c7b0cfc3a34e3b83b607340564e3985ba09e20b1c0f102c538de2808e069c67223c4374e2f823a0612714c7290d3a1be2713c8c505ea4a3c1944e23938a1bd270fc82f10b5386617a83289c1f07b41314e0380c2016c7014e0980c2017c6fe4e07938a1be2701c4b108b1058602e805b037605826fec5a70c8d37de26b852a9be30b1c19892b89bdf0184247881c9bd7018c06280ac9bcf005c10a4de58a9647441a280ad00c6061a6f0c5430a7937761d693309baf010c0414dd3808a086a6e8c6df0435373605a8451007201ca6e5c0b508a200e427a4dc98a92062a6e2c1ab01c2052a6e1c6630901167e28b85998b3e1cdc2cc4dc185820ba26dec06f1a9606fa6dcc19d061e040a6dbc0db0346059c0a54db5816e00e422980729b67052c91280e90a6d36c61748daf8156132a6d5c09b05d136a606782e88abf147c2af4da7892e1592300c02501ba037c1fb85fd8bfa180436843b987720edc368482380be0acc4114da585820dfc6ca458587660f7a1cbc17b0b0a0e3e1cb838f0e8d16160bc858505da0bbc055807f0999368624a83f09b3f225442c85269b33153c0df4d95819e0bb26bbc0cb1aed364e20b83f09b23122440e4d8d836202b25d0c5d30c61228e0228ba11145362e1c587469b1300b41ff84531b0f015c6c2d31100e1360e8f283729afb0b0c1744d79856a49ca6bbc38505d935be245881c91a30a4c4684d6ba47a1edc0de4d6386fe358616082ec9abb0d840564d59858206d43374d3b836a34ea6a8c0d90215353e0df80711a974a043db4d4387660f8a69fc4a107ed34ee167919e9a6f12841fa4d2f8f261dea695c78b096d349e1d68d2589420fba192c2f50649348640091e10649346e22980709a33009c10d4d17892a0fba68ac3030fc620241b94d0f8ae206fa685c41707dd34262f983f69a0b174c5da4d01a376004a264c4950991234606288d085330a6414b87468cf717cc33d4cffa51e231267ec81d246133ee27380f699f3472410a4cf782aa03f2679c105267e04d2677c1b50abd003e007801299db0eb41fb4ceb8bbe0fda609c31f0265))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c0218080a6bb19642e0535b85e645c29acc54b03154d5e0b48082a6ab135c274535385be07128fdd1fb0af14d46299814ca69f133c9a5c58b26954d3610a85daa697163c3a35349847a4132406c3790af221c4406534788be132a9a2c0ed024d4d0e0bc8746a68305740598070a67f1e4c3d34d2f806a02cc697533d84e601ca99dc5af0ba94cde7bd8d8b847a3dfa1c9c3931b154cd611e8fe6a6631fac184532f8dee47ac182532d847a4362995cf2f047e3db2994c8dd0b910e2e1c58d94885b10b41904137826e0c4a993c23920f94c7e3518304a63b169c32685c2a4db16bc2eb4f17a4da3c5a317c6310c5e16bc2ed48cd80ba233298dc5d31ba54c663f18308a62f08e47f14d2f82ba34ba98ac66300fe120a989c8b526231f8c181530f841a196c2e44d2f80e234bc07b526586824992986c03300ae0f3c40a876ea617159485652fb89aa47a297cc6610e8d4bce42292eb89aa13a268ac2f31a294b8e40492d185be0de28aad155256f2374181529f9ec642ec11e90f0a52720541e6526d846e3cca8c2c347230949962a28145030946f62a28746a2ef091c789486b847a08e483448498ae6212443550918e7e4b42832c33f066d41662a2818aa04f205c410501fa3620fc2802c4a307e13f6e2fd926c9fb30ebc22145318a621fba7e9c1f704593f3604080851f830d048bb4fbb8a4604e23bfc2a90efd3ed6027819f25b93ece1de86d09f5b14cc8e24fab856208a27d0c04707c93e66072810a9f2f223c42d45bb8dae1f843f5875d117e16ec37a4f9583c2048a7c9c22f003e02b278ec725067a1d1a78cc74d23792ede5db84249e130f1c77bc5a70b813b9e35086a325ad3b762a4859c9d53069c8fc4e8b8ca6082418387e70fd221f442285c30d5613aa272c6ab09ca171a725c89d0d2d27263a18741030e061401f8084925f16bc49749a18bae17540248ea892bf257c44b46418cd216a4320498f868e198c03f82a092eb0f441ec80288113010c04447e58db61f924adc0a512ab00841fb4953a126429c31e90b0913f21ec44f494b8dde251e3a587129277209c8ea8302926321cc35384ea925f18942ea492b8dd616a48b8492980d201942a2853a92370ac440e490b877e3a2a483c01f0459241625889aa91f747ec2ba48f7897e1682358c6b111df211427448d7908a1ac21d0c54b08fd0e3696a831b139a0e341d088ef11f6242c17b86e7120a235c47b8501120d23de47b80f1121b0c143f588bf0df1242e47d86e7068a249448689050a161be445a883f03aa018c0328187030215140768fcf121523fe076892891df252c37388ff0146007c116839106fe018c032891b03020e54477491b92364a7a477c72111de192c4be491b8dce1c8405280a3014201946f28fdb12f90e567d58fa106460e5247fc34311bf018c03382a10536198494648dd90fa1f9a1d0c31b139a24ec37383a1116a25e21d0c38d11fe246c96a831b139a24ec46e88df06861b9c051806300ce007c0328879045a18744bc88bb0f961da41d081ff12560a84168837f0722092c7d08395061e3f340ab815b1f2924ae324866112b63eb44ac43a191ba237c1a1806900c6019c14d82a305a20dfc1c886491f560e544ad83a10c3a18f4348491b8636273449d838d11fe237494f491985e60c1246ec9251fa625540ff88dd01da246c17983070fd622fc48c48dd8686018c0338065030206241c8874105410e3618d89cd071a237449d4925868a018c032892a924303b40c44919a2be14144a948dd8dce246c46dc20505e64164181438d8636273496a8925071a007c1358015042a236c135906500ca019c80f80a3003e08b41bf92651c95236e051801f045a09ac04c80671232236c784824305d2424246dc0a300c6019c11c88db1dce3b741bf92651e3a3bdc187815911b9246613580a30132018c0338065204e3e721c6c0a304d60264174838c872b018c0328f931f410e36128838d0e8a1cdc18d89cd072a0e7c1a48919128e1b9c17b8fd9064d246649282510e421b544a389750dce15042a1898f130a1974703439584d6018c00a801f070224641918395042a3eca48cc26b002a007c7cc438da5aa0c6c4e689a1139224940f0838c91b708e411b8f18872b09c41368fc0871b0e341ca83810722028c00f822d11b62464498892092331c8436a92b7123208143f2c7e5100124861358015003e08540318067200a24bc36f87470cbe24840368fb51f2e0c3c7dd506580ce0b6c8324e4ba00a392c46e493184a24a4c1028930a527251c373898f0df224c4833c8b50fc620027ccd067042a3e62813c27305d2409a833c06300ca09c41368f9e91b709ac00a801f042a028c116806300ce237446d82051f3240141918fb39f6609bc83549c98636273449289c911ba236c3738205100241663f588bf12f1272618d89cd124a4a7c4e4492f840a081c4974921840a2482822c6e712f93f663fa8fd5916e25e27d8c5a70b8527267d5825113913eae0338fd51f5605640ad8fd89f573f5403180671efa055c7d54e4b80c6019c7d881592089268605180a100d20db4008497d8daa27144bcc61d0ded25d64d088ee925715240ee818692531b5428588af104e21147254925868a029405180a100c601940ea92990302061c6f280ed0a8a249496d87e90fd62114494897d12ea) (ReplayFast.packedGroup 6 0x4a42728c2f311563942a43d1d5290b1a8c18154838a023272a40c20d286d51fe0628080a8fb093c6fe5021a04213c2a23d44710fd116e38e845aa8f7220c4594e618bba175c1ed8e60a8f3506c63a547791ba0c22a3ac3410a8610f40a2939b0a721b2c36788b9066e176c234818728ce3aa2a39c6cd117151c60ff85d6a8df4f5c7ee546d9fba2f7aa35c4d5280b501448c4c098a02143460452918db24a42a34c20d26274c4c8af546780ee074c0c34f0983720de230cc6191e115196106946385e60c0a9bfc4e7247d116e1e4864f0db222bc41393b5106221ec22d827126fd4e6e2a2834127353ece1dd8fb2a6634cc43945461867a3b62a2fc5010a163252a2ed4531991516e106830894f7193453d4a378ca2193c51b42679cca01a41338341028a061c05580a923b207541b554599d361ca2a2bcab517260834a0f5455a8aa196c32c8a7ea8ab2aa432e8c5294f719443278a7aa8a7142c0789406a8a30104041544f85a20a72a26c4930b39501e7739406a897140458754498192020aa23c84509e1511628e90aaa3d747ac37a544389c2052429c54418fd21fac42287290d4e13ba9dbd3b709dd50fe36d8e069d333a642785417a82e331aa1ec3b509361112a1dc1a3034e0ce2a1cc31d024150de38e85a70c9a50d68d585c2a6270bcc9894e3d8e4a38f2a19c493099d50c690e8493090550be054836aa85b009490e542b86863b62a14c62f0bb9509e15e8268a84b008c012826901564872a08c0a701525042734c8071cd14ffe07692da9c3304b470c4fd58ca64ffa446cfd51119508e26a8894a84312d430f868ea83f0bcc18344c1898202b2a0ec6dd0e921d1aa0dc50518c950663728ca49bfb19346fe541789fa328aa0ac1c901594e7e09e81869c87152c45a88bd107e21c472152a18e421b6c9504f97908a21fa34dc49f0592504234cd39f0d321a6c3238f970a554e7e4628e7d10aa4e7aa09c3bd075e17520fdc1fb03da175aa08c269004e4872606c5010a1a3032a07c501193150361ea892ea8170efc2ea5409835603840a654078df24ee645a87e3107e4ee2a02d00109d5500e0ff83bf0bb5500606684cea7ff184c9d853fd916a1bea98fc873104e22d48ea931f0ded4fee0788308a677188c99d53f99d3213ba9fbd1d506114fd6282850f17fd4fc607893f0a3bb135c6fb91dd09d14fce74988b4a7e306ec48c880b06f14fbe00d821aa7db068c1cf53eb8a1613c29c1d38302514fa617182a49db31b7476c53e785e624aa9f2c66919094f8e0f685daa787192c9e153e1878e472a9efc6070c4e0fba9eec4b518494f6e25f85150b2d4f66313860687af0f5c24153d7908e1fac48c53d587b6084c2ed53d38daa1b6458453d1834602b2194c6ad06514f3e1ed84829cfb1c7473e53cd85be3ac29e5c2bd05d94f2645a86f4a78f1b5c9da53c58c2a3c229e1c4b51d614f0628484fd15c14efe0f982c504d14ef606d80fc981f142428584fd181d28963258a24a777068c0f14ec99bbe3b442b78ec29bb73b242b585711bb54ed638e864d27694ee627593b78d5e0c12713c7211c4d28963298a24a76b169c73e53b38ca6336a9d8c9c50df54ebe28584fd16253b266ec856f1d914eb618e8e84a75714242858aeca7531c7459a53a78ca6192c59551558c1645527e6c7251f9936f60598dbc9047066441150918e7642423bfc0b50efd4e9605c81be8c03128c30052e98ca64ba29bfc64d26fd4cf601b933c9f77066c7dd4f098c9a3c228f0c0c923c13ebe0eb8fae9a3702dc68d53a3819e491292cc2c124b1469606b91a49b1302dc6c448c985662322461c02d11854e762a2939ca74307d4118537380924dca9b6c48726d919d60d78674a6c306bc9a85341818e4d8298ac035268149ae2a59314a47f193491f46418c961902912c0c924d50c2e058830a9133001444c4d9d80ba1c8c0308d9c9e571c8c3928151004a4894054921d035a0042298c1af0a611e6e162879a9ccb3cac9d0808484cf34d422280270776399413353a18032006c13180ab08894e7e355852aa73b051429d539b828a4e6629c86cf238141be02e805f1c313cae04e809f04c6009c2224f039e563c0c11e906e9e5708dc11c8f2aa72f12846ee427984f224da719c4b10ae5382638f89a884f309e44e347db841a09ea322c1dd1db909e632487db04f219147048e32a72b188c3888607059612846ee91f30bb138ce48b8661137d1916324871d0db638ca13cc71d0db6018402f864500c2016c02f916704f21a1c437882f08b11f6e3ed865f131524468b382788fb726fc32487db1222198c9ca89828fb7192402f805b041a09ec3ed91d50fbe1b6c18186a90e5124463248911272b38242d3888d10f64ba610492e8a7271a5c0dc82d107454e4644887df04f14e3e15f8232a71b008c00b821aa71707ac11853898ca617029c3c697245a1bea9c2d21500ad4e0e6a8812a84a7127c1294fab83d23eaa9c0c04501f94dfe1e4923ea6fb192c32a865318a54dee32b8a8ca6f3308c3348c24a6ef470413f88b8a6eb187c30e8c1c8a6303a4298537384fe174c10cc1ed043113d605b848b09e94dbe2db8028a6db0e9c2268434a6d70db41b5833d23814da62f990048f9f07cc3e7536781d214d43f75365807a0ff42df83ce8ceb127429985628ce719cc0558674a6c3)) (q (ReplayFast.packedGroup 6 0x175c1e991c92a314d36325937aa6471c7c38e8c6ea557152c32f807b279d44762a5865f003601ec1ed9430a1874c8c10a82fd0669423617986e7062939a636685b3297135466a88aed1cd22c926a8cd512756143c56f4d5195ca1434580438386820e0c0a28d511bca12842b24de58142531a6a8c65f28ea4e7263cc06300d2026405292aa89db13549484383a69a0f5428e94ef09da54bc6a8838318f135461ed83d30cbe0d046079533181131e60ea8c7900ca028405180a51bc931e61ed83d30cbe0d04a9995172a624702276c55d269a0f54600851d07b60f4ca77854b0cbe0d0436f87250ba613b43a78b272a46423488e83830726303c9f190f9046e430a276c609269a0f54600851d07b60f4ca7783412a5e31e40ea8d510706303ca8086c30dc20cdc096816d09d9303e032951c9803300460793f52a5913b663c80ed0db64d341ea83bf09da4faca698cbd1d3230146388c69096a2c629f5c55d0a96197c37c88b5107e4faca52847f094e3224325938705b62a42276cc7901da4d341df8cd30df222d441f8c7b09da1abc4864d5187b60f4c6a85531a32e04a26a8c3411aa204a48cb951c9aa30d846a8812898f3197c9a683d307b60d042a595152a6254cca9794ef18f20e0c19a86cd05fa08542eb4c798a960d0463c553383f65462a98c3410a9654549a683db07a654042fb86f098f30f5428e8c78aa03546401184e32a014f8e3e78c09aa2e0cd20fec1fd04be02b2600cc0118124f8a63cc1d5030a465c0924c0198c631e42838c00aa5f1d3ca77552b80ca007ca5c53e3983213fc64d532da1564cb479f534da7c6197c9a6940d0de2152c32f94312a56018c03d95012a3154b66348503180954ae1a086cb0d9e138c2ed814111714f8e32f93e3269b009c00d85b126994f8ea77874f0a3a152c32f83412862018c03d80772a5611e49f184ceaa57197c2a5943100f6018ca778341243a4f8ea8c9517015602a401193e302160cd48e0838302da049aa7fc4b1096a2b72734c50316252c663ee854f1cd12b065658ac329fe2b02571c71f0e3a2c6a56ac6e70dca2b0251cca3916362b545718b1905ba12d433490f6aa531b9c71155278a9e2c4aa92c49d0ac9548e58f854f162954861a094b9030a062400c81d901094ec636a93b0aa3f197457b551d866e0ce40339516aa3701940338338aa330d04a8b8029028252e2a8bc2fd05fe00a2a8ac06500c60622a89c1d3024546a636d91a8aa231c7491a550f85ba2aca65ec71f0e3a32f2a86c54f22e953fe21794fe9c5322fc714550b8d521a8ca1f5431a8621202a84c0c9099d541e37286e716e1484e07b9213037d541636d8cb3170a1c7c91b5503875e1112a80c6df0e4a0bf42d986d0a9a3192ca6854ff8a9e39a48ab54d38c96534aa7ed4fd0c9e194454054fd9566197462e54fb8c461c5a53fc64b14fd53e632b8a4aa9ef07641cf501f8b6616bc80f54738baa51cc2ee54f5840a0c0aa79c60729e3128c1f754c7814e06d48ec54a5a9ae2a44a638c7b0ca21c7436d8427294a31caa06c65f281953be36f865f1f8153b60ff946316f152be12794aea9d704b429554d9869206e41bb54c7956a022422c8c8919a2530436d8cdd041a531c41386a50d5228bc0788307299f1f9c43e92e8a98f475442094c701e20c1c7ee82f316e9531ea3189f4a8af1c7c65f49218db6209c43791d508920c1c13d806b1241510e17983051aaf0de4416c0ed0372061222cccd11aae20b41dd8e7108b1355e2a58cd1011232241a08d57028a4e6c21e85390d9e0cdca338ea9030a03b46568fdd108e33743f594569aaf109c04494c1298e3342449c0ed1125119e28d87a488b30224a6094ce8113536422c83af077e1b6c213846714fe0224222849319a228bc55a8c5f0962355a233d4d908b2119c1ea845f07b63344a688c89077e1b6ca75944301fa28bc61293dd01e214246bd8e98a9d7309465f8509291153a61029462a9cf1b9ca1f54898e3e5222a70c60f1d615356439880906f120b62c6854504ce4e6a22cd4d9084e3344a6a8a7f19122ad45178c5f01e21164a73882c88b312c40368458a9ab535421e843f19a25364a708ce50cbe4cec1fb54e790823f7465654e585ba1a4aa71c0f112322e12a63c6db298d538664494dfa8a628baa6ec1ff0b5e536e30485d8a9b35354a6bc5452736099c32f9474a9ab3344a6894cea9a7195c55954cf8db6533aa68c6571569533e21394c7a98e32faa66d4ad0309355e4af806d1aad532e1d7858c94ff195432b8a7ea9931b9c5c954c78e3e22bc42e915719594c46372943ea2db45b445a86ad2621531635192b6a98700fc0405459841a5162a60cab50cb63372a5fd157195d52f610694a8a9771c7441354b9a3820cdc1638262a96f1b5491b8b8ea96b1b5470354b3a15208f479e54b18dc61b946544e238daa388aa57c349067152b60768918a957081455354a98db65162a53c6db1902520454853e3a7c6098a3b3c7670ded5296457885d22ae31aaa51c2d11e11528626e8c68a93f455c57e549d8dc61b946534ef78cb621ca477cef710ff23bc43f549b89aa3242a4cc6d910e5525e0ba82a2a35746ac77b549596be4f9c62d53e38b664f8aa42c7eb2909524e32c949187924a42a47c509078e13a27e0c7251f81523602483e2a9171944457548989ae) (q (ReplayFast.packedGroup 6 0x296a268c383025a0514a2b84d10e9653bc9f18cd1112604b436d88af10ba23fa449c6db115e217444944d1828a515c09686db09a24f8c457885d19a2224c47fcc4f294a32d2449cc6d1852459426e8c6289a30514a2b86db070631ec668864b10e61ca4457889d0fbe21740a2911d0a96197c096806517ce2a9c65a82dd26f637dc21384d10cd218f466691530c4651c2268c6570cbe1a4c34884a70c1211fc2eb806b03fe09f21c1c383002629fc04493d309a22be45848b25166612c438e93af10e913462688341002605141c1808927a61514543854d275229fc58588ff27522c2c28588fa905b0d046f289c91027027c2b244d187060224591871d16024f4c53f881281130e0c009808919a62b9436d8a7f19163184258887509fa32ba044c01301122a1c2a6838309a20d040a286db14fe1514416850b11261c7447d88ff837223fc0c248938a160d040a2854529922e4c1798893121920b636d8c3119121c7441391d5096215dc5b681b9299913461a08013028a0e0c53f8c7b0db639a4668871d10e6209c45a91d5171226d417986e729ce2bcc37b83030a1a0bf417f860903fe306c4ba85d881131b6c1c18013068205142a284d129fa2b8c586808917e22f545ee871d096213f443a408987060d04009814509a253f457185450db62c3454084b101121c74439880910ea13f454b8b7705ba0bcc1bc882d235121d6439886d028a15141a091fb0ae606e42a681872732399429d408987060d04009814509a253f457185450db62c3454084b12a1e32ac27e80890a9a15cc4988a9d10e90226044853a950353f436d8a8118ba2af45ae4b0da9fa1b6c6438a8f17b22af45b54aff86d64762572c71d19c924c62b9886d107e24c2571c4d1070653f436d8013028a15141a08aa5199e2f9416e871d10e6209c40491d528862e1a560c49d08892af638e82f305ba21cc8d488091aad2a76076880f1e120612549c3c3239513461a08013028a39a42a283830dbe1c94543854d0e9e1d1c5498a7f153a0d242688a7f0db62a44644951117b52a761a081451bca0ce403391e323b12a4e1a081450db64f8c4da8be719a22a9c38e82dd10e645f4404834906f247640dc809d1391134628586db2a16501c71480ed0fd654040c48185008606e4268915c950f05142a294d70a7526864d083b10a79004e1c1801327a628dc5438b1d15fe2b8c95c8b0c950f004c5438b0907062be459293d309ae2ccca939174950f0e0c00993d3150e2b8c5498a9d157a2b8c51b850b096248dc5604abd8a1628dc5718abc953b28dc578842f115e2174a4f4a93946e2b8c583850b246e2b2a543cb01146e2b8c409d2b9161d04ce9f5947305fa0bfc4ba40138706004ca7e81330db632f454e882723aa53a45be46f985e646a2099c6db197a53f4457885d19ca334c630842f297d004e1c1801314fe04cc37c850b10261c74a73943f0dca2dba409ca7f0db62dec54d82f31c521faca7a45dd8e6a177237cca7f0db64c8c543882723aa53a45b14133a8ae31b436d92b91919004e1c1813300262b92101c75110260f3a009c0130a16135c38f86db07f20d0472d88af104e539ca44884510ba475445b83bf09d603b407780f304061be40968e6915260bc48aec6fb28060c0a4a0c1ff0bb11be628584d722ca1be437d915d29ba527249fc5af0bb1080e1df850b068216e45238203025a39a48ae94030df5080e49f89410a1637dc1d383cf10261d44101915c9cb71c7c9fa4a93868254ba009d15f27c61c7c36d8e5b2572541c54986db0e3e4ae4457885d09ae459402e882723aa23143f68155063e46945b882f322e20c0c8d483190b5a082c0288012a5731b9471b4e5b8db64f8c38f8e5aa2bf4f8ca0795049cb7209c8ea8a7929d22d5a579c3412972006436d8827116e1bdc8d4860901da547c9f54aed8a0230d2572ca750e3e1b6c5488b6d15870bcc41391d529e927163ee8c6680271c7c8ba889522ca066c2d580d5002504ce1c18133146e354457289c515f22bb45848b1d1666135c2179532938b04cc1c18ae5146e354457193d3138a2bcc91b8ac295e728dc57193d315e6396c91b8aba9cb7135c1e1953326aa10bc42292b915952c5e26b9533085e2cd2579ca37157b48dc55e49c582660e0c51b8d5115c64f4c4e2915f157d2b966a88af315ca2b145928b011cb62c5a099c383026554dea6d84e8aa6b1424a99c3c3095a13a422b94db905e210aa01c1ff29b54fd632495330dce500a72dc3c31c0f1b9c7034133a7ea04cc72d94fd19823184613952d8a1254b272dca7f1cb554cea99865d0c9e292aa01c4d70db60bcc37c88b50fc620fc455830326aa168ca01553396b619445234e5b8a164eaca738b7f0a16539ca448b5f07862d4a099d3f527c604ca703ce5b26a904ce7038cd2802704cc3d48012a7eb31ec53a8c8b27ea4eaca738b6c94eb29d432e864f151929d6616865114e954c68b99242aa5f39a445c94b90bb60064a8fc7412a0128de51b951f147954b61e19488aa0306140c480c50109529626b9164a8eb006401383dea8af1c7c38e8cb2a7d739a445c85d6a7571c74a2b4e07983632d49d5850d29111a8e71487eb06061aa43518e06a7c74f8c327865114f14f8e625865d15454f3e3548302a757313c1e18c1aa6f716cc2d89518a3930d04734865f0baa) (ReplayFast.packedGroup 6 0x2bda58bc14506823784738843d1bca159257bc53b15e711ac0c34aeba8c623747d84ae38e3e1c7454d4ad385e60834568d2b71f6115462a88696913f227c34b4ac38e3e1c7465b4abd894e11ea55cd1730fb92a1e2d486eb0cd2179e11385e69503085c55c8a3515b22b4c56b8227040e13f48304a7b90ba2712260c10f0226061225cc4b90981115e217845694ef2d44537945915d529d61e39488911f10bc1e4935523ba210c096888f28fa4702532c4b11d6113b61e484ec94731374a864a378b4e0bcc26e842a93f729eca2a49c98e4a52e48e08023004e138c93a45e18dae50da1edcf970b910e0e25784568113175402482148027004c0448b0a802702245938013028a02241c189c929de1d2c1ed86230e1218a42f049c980260d040a28545150e37945718a870706151439283411db205146f28565013e07544e449c58e3a522a4dac5af27292236371888d0c81268630e82df270d04ce91686968027004c0448b348027004c0448b1e8027004c0448b26802704cc4d083d5223a197c00983410c5251cc2ea806526f526860448b0b01121b6426b8afb2a4645d243ac73528151a4e24e8d34826704cc009462f877e18ba268c4931a6904ce044869309a2188c044813329de1c245938b0b0bc30b9c3398b3514822bbc56d8b310a120b7433490fc82671344311860901122c9c2638a7f05ce19cc51c813315a22bc457b86d90bc113460448b2701122c2c268865f0a9631e44fd83bf011221d458f493185ba407243ac8750a125344a44487581122bba268c4d101122bea268c089164e2c7c099cb0b089628dc268813315d51a4e3a594ef164e2bec51b8b1f15de2c2c268c509162d04ce21784d72a6a2bba044c341011204cc43a874b29de13440a286930f462c72349c6c3136913463498089026621d426889a10f464eac3a594ef138a04b453f8930938b4eac36d8a6514ea31bc46288551389299665f8a7f2a5a30924d0d3ab0d26134436d864f118a1ca442a87eb134210bc8ab8a9929d22de2349c089026621d43a594ef0d26317a3d1c51b06361e8a349c74b29de1a4c52dc6ef136b0c6c4a34693a75629fc36d87290fd630c434986db09ae525243ac38302661d2ca7784d10db60d0439286090c52188c26389b50a8a3b642e78a5b14fe299438e8873113a12c443a93e50d1d299653f84b114ca3a8461283c31911299643a8eb105b62a3252dc6db14fe317c38e8c3110ea12d45fe487590e6227443a868f0a124de24dac74b29de18a43118609068229fc36d93ab10e6227452d89b509621a5c347866905b62ac24dac6db275621cc44e874b191212c434793790a120c6c4da4a5b98be2ff425a868f0cd2316a4dac873113a4e4c8fd49318db61ca43f583411cd22c7417891a9060603b40ff85d70bb21d04a80882d80860622349ca7729d22d522f0c71d10e622742f0869314ca2a0453e469385ba456c34884b50cd22fda2f0c4b1279904ce1c18341136a17842a28145150e37941ed8a9d0d9e1b0c29e806902661cd44168713023e1c422f0d3ab136a134436d85e114b61a4c53f87290fd624c44d0cb7f29d22a7a498c5af0db64eac53f88af10ba1ca43f5887310120d04498842f12be455c1df94ed0bb124c65af8bd715060b74498812d1341296e2f093ab136a134436d8a5b14fe21cc462889d11122b0c57986db14fe22bc42e87290fd621cc404834109ae2af462d8ab117de2e44a5282dd025a39a44984abd8db623144448b2305e62af2591c8c5111224ac55ecabd16bd2c7673494b91172006401383df0bb12c364ba85d495e7311465d8a9f17c212c433494e494b717844da84d10cbe44741ed8065161a0f6c325806527561b6c4fd83bf14b6305465d8a9f17c212d416e94e094b71b6c439889d14b6135ca44850916a64f9c6114a5b990a2f6c5488a5b180d27ee88e865f15e526863ee8c3d294a31aa2f0d3ab136a134436d85e10d2629fc39487eb156a53a45c9469387061bbc2d783410cbe152c88e940d07b6175c2ea8c79027a0f4ca8c90c303d627ec30345e1a7561b6c4d08a7f10e622746448bf3156a317c6708cbf17260b7425886eb09ae1a5c34985e126b5268632f911d07b6534403289a1161b0f54579d37b0ba926869d58873113a3094670860f1341296e3078a5a95c72a7436795250a792b0e6188c73190a2af62178640953b470476a8336936b0e0c31484d10c12188c4da864b0e3a1b6c439889d153a29cc5408ab0953b1c7436d8873113a296c5e68bef150319a4a104a5b85ba456c34884b526f126d61c182e70c52182426886db14b629fc26389b527ba2fcc55a82dd1cbd296e1c182e70c52134436d94ef0e121c2c6448a8114b6195c52f8a6f0a120b7c86c4a8197e62ad461282dd0a12398a52dc6290c1226d6439889d13432ad49ee915b17e5243636d8ac291ff047c71744d18db60e0c268874b29de4f8c6688b890e3a1ca43f582f329560c0a44dc883113513461a084d11cd21b6c1c188ff27c62f9c6278cd1154e1c744398729101222743f582dd121a2e24498c2f328c60de418281ff037203b42eb874103092436304862922b612bc60d41339cd204cc4d048ff89a21b6c1c18cd10e3a192c439889d17ce2a9c1ed82dd0c12188c348866919990f6e2a5865f068251cc1ea83db18f24722449c2db05be)))) (q (q (ReplayFast.packedGroup 6 0x116466845bb8dce16ea22cc20b17e22f74326871d0dae31ec553882723aa21ec22c4bf184162c9a5f2d4e714952dbe95b923e91f7083417988fa84172f740098bf116de082c9d58be5156a302e5c994bd16692f969d5850b0daa169c5f2861b290254a45664be5953e135c614420b80262dbc5ee8bf10a161b541058bd597ca2ad2105cbd509a6004c5b78bdd0a161c742d38c0b041630a636a8a4114722932105c6d52902081c56a820a9817186c5ee4bf197ba004c6448b0b0c36529a5f2cb3316692f760fe801319be07f455b81fd0c321b5c57287290fd62ace59b94651729186632d864d1565116636b865b041a516c9bf86a2841f4f1c32d85a70dae23144448643091e209c43d861910e6227430982dd08b224445b18697041e02dc68d83c917b34a9c25b44598c2611648a94bb98a161b5c3518873291216fc9fe4b33841a1a8a58ec3bf08f52af6408877684db196c36b8873118a50dc44e88890d2209b458b45bb8dae0bcc3ae86b10b7622cc18185bf0de92ae617992c094731b9c7284a37a90e209a49dc6d71fa9082e37a916b1f6107f60fe820b00262e0463a81fd0416004c5508cc50ca21c7436c882723aa53a459049318dae24ea0fec20b03fa3342432c7ff10ca154a0fec1fd0b4e1c741058930926b533c18149318dae32d45538b89193a2c9c10682f309ba23ee3768bb928c5233603d9358912301a405646358a8a05141a0843f163a545a0fec545028a1b7400983410c6a1d2c0fe4361a3a254ac19b836106be24c40564635828a0d045ea86cf2a560cdc8e082c715fe05141a08bd50d9e4704127952b0a8a18d4105864d0392531c0c3853b00d6109c6fe88910fbe1f6c5534635964e082e105801302aa0c7c466893527560dbc6528cb919ba2ab4597854f0ca21b6c46288550fba18d464041fd97aa3c7436586cf0cca54ac19b88b9238252e48e883610f9e24c40fe48cd919a082c009893506820c7c9d586d706de055459188c510aa23ec65f8cad19121f742a7863491f71b5c4378449118a2154413874b06de05542d38a37137a0c6c0ea83a305a228e426b924322ea04b431a8a99187a08342a58bdc8c6b209c420887310da13f47ee88fb0ae618d40c780c11ad528e66358b6d09ba225617986ed112928de2d386d710de209c43e89bd0a9e2a646359481278a18243d18c10937b324c5bf8c7305e61bb4a1149358416004c5ea86cf068205148e0833706c21b743a585451e3a19948e891f9126310f4250939c919b1b5c105834127522c5459a8acd0c9a233458f952309ba2314413917510aa210457d87dd0a9607545998921825a0612466cb150dda2cd42d3864d126e24d49d486d70682147c0a28bd509a61b3c8e094b91616093c0f284fd25224f1c462917107920f041e5888905f62c5c3ac848f104210d21bbc6171d15099e1048a408417099c009820b06ee32e462b8cdd194a2cbc26e854f0db645d222dc3c718610dde009820b13f6099c9d583770dae116c5418ab514722a6222dc6d70e521fac466845b166a0834a318b9288b71b5c4628855085e455c22d8c6a919b2bec106946316bd0dde0098267041627ec1bb8a9e8417004c591820a8c7f0b7c30b86908a4f109c16e86d70e521f7c13e806b22a621bc43e923f0c7a0efc55e893086ef1b5c9d58b1f041a1ca474d8b7e84170ddc00982672756082c0968ca519721f7442e88af08631b6c59743778dae082c096826727560ddc54c8ab9153d0dde36b93ab104e23148ea885506ee2c7c3ee8b1486ef0834a318b7f0fba2de2105c0131646004c133837708964eac5f58b2f19ba2ab44de8ca519721b6c2a784dd118a2154294852708622e3c36d88731012209c8ea82dd0dda4d6ca31923506f218fc105834f119a24421bbc01316de1b5c1a0854b04ce4eac1bb8a3706920cdc19c82f1049e2f64106892097b31b5c9d58a4d15322a7c26e86ed26b6169c55a4a378682152c9d58a3717ca20241ba81b9030a03b45ec4be58dae21ca5eec27d00d6061a5eccbd9041a1be45264bd98dae4cc251bc6d727562d245f08bdf146e2fca1bbd3ab06822cd456d8a41162a0b744e28873108a20245998189030a01ac0dc8911295e0dda599c0ed1fba2c2a58bc5a70c852bae1048aea84f7083413d845996663ec2133c45904cd2a063929271297111660a28341162e1b3c5ec8341028a2c5c367854528ce0cdc8e0824f09a62a04009853b087a3aa40c280ed08b2192c5f28bdd1902142427e8c0a97cb15140a2853b084e4f1a5eec71d165e1b6c72c8c8088b3116459a4a819502099e0a2834117aa1b3c8e0826717b3379454e42678a8a0514133853a97ab15140a283411ce214f46f295249503004c5408b238c965302540cb2300262ab45408b17068205143678a9d028a0d0458b86cf2382093ca9586db0a8a531c29d842708b239f438e86ad040a24825bec6cf15ed2dbe32694c096470d040a28b170d9e2c8c54e4b638e3a46aa5aac20d261e09ec599c7df11012c8e0a28341162e1b3c8e0824f2a562a0436d8545298e14ec21393b508b12a065408013165d2c7607d807b03112a0600983410a8a146c9d386d72752051458b86c10d961b3c26f91c1066e2a7412787cf058e02a40e48679030e4f7c0358b0b15022904488c2dd12212bde2a28145068254ac54e81c9298e) (q (ReplayFast.packedGroup 6 0x92478644c38daa38da25dc65512f911ae0da836a88570b7c45042f186be35720edc1db09f610ac00985490e9a07742cd852b0b4212ec26183410ace051417881870d7601ec2398fcc8857149c0ed8b2308d610ac55a86d70e3a169c5488a41149a2a7c3738ab8885713ec00981d7085511ae29381db164613ec00981d7085611ac9d58c0a88d718d43bf86130a1a2bbc5698b528857004c2a483410e4a05140c3842b08e61194235939d0d7215f231ac0130de613ec25f842b0c691dfe30d89108c6b004c2a481d70f8a1cd425f859f0a560d0494c85670156127457f919d232e05b4a1c4507981a300c2838c668a4f2c8c31a85268857004c2a48341028a1dfc54e86cf08551dfe00983411bca07342cc463580261d241a085490e4a50747d781d70a5623bc5be86348ccb4ca4181446b828a14f21b0d0d9222a1a1c890427b813a026c1b5420f80721dfa0edcb2304f6004c107874d03ba076c2a483410e4a24c4a6486130dea22d441f880708d61b3c35d87470cca18d449d84d709d603b41b0446ba992184c17893ab1c450d863a681dd0a9206140c5812d20322252178c14506c2242a107c1db041e09ec1788b2308d624ec5f2871f111e28f2235c6bb002615241a0872508d6199447d874684f709ec0ed49bd85820daa447c6d70cb648dc447493b95362c6a498cb07151a51a45b4420f841e076c9d5893a911f2ccc565427b8e3a24ea107c3410026076c0a291c1049e223c035893102aa15a4591827b041e1b5c5ea420f8c261c741078a990dca388a13dcbf30c262b6c13d8a6292632c8c6448613161609ec54846198e3a3222105c3c91885076e10581db0c3123ee009874d0d9e15241a081451ce214f42ad85590b1201a4222818715fe006c04e8084912b15243a384731db918d61a0814515e614f230cc6190a4f2b9436b882723aa2acc55b446b8d9e004c2a4842b828a14f4034863483b72dec0ed801306821524392941d0c9213b464489bd275632fc26b852683b7004c3618c8d00260d042a48725283a192417888fb08d6076c276842b112a083438e82f1126113b62a48a7a83b72c7c0ed8a9f041a13b4106871d29522d3244ac4d70b4e1c7436b9489104e0f1c5348895148910ae26b85a70e3a1b5c53a8ae108562aea47dc01306821524392941d0c921b0c4de8a9118e62c2c3a489110c121c4428a861511f5179633485e491f7169c38e8bff1696137447d49bd802611ae1a085490e4a507436781450a7a11ac94b491196162b4c5b6488f802615241a092968a4f1b5c94883c714ed13b61e38b6e8417082c5bd891109da33941a08cc1111e3182276c013041627ec5bd84ed0e9a07741a08549028a149a488c20b13f62dec2768ae50dae31a46438c2f0b4e242c096814518e209b48b2885916d62254584490b80261d340ee85490682149ea5c91c12a42061c00c925d1d5e30a41d144ed95ca0d04645852709da09b45728c61111e2fc2293c341028a47041278ae50dae004c2a481d7030e01ac55b891117e9082e10585268a570d0409e8de48a4f339429380130e9a077430c8549195e322c26a8cbd0f8a309a293cce5195e322c26a8ab717ea2b9430c86d70026152416e890b19822714439884510ba202427580ed165604b42958527041a2cda485c0130a920d040a283372382093c1638c6d0ab607349ce8187084e01ac9c88dfc91ef10cc41a41db953e2f8416e87490a9214549ed88f70352076c2b380ab094a0bac87e8669197614a63778caa8417004c4de851f04160774294813d11df1d242a48faf0a32159c25d85a08a53004c0ee874906821524392941d030e11cc28c85a0841726f4591820b002632242948a751849082e591820b137914a626b851f0e9215241a084bf27b623dc2a681a9153a159c0968169093a14a423d890b10b1082e57b84d70e3e004c65e88ef0dde15241058a7314f7075c47b420b8dae082c6118bef11ee0b744e4c1b929a923be57b84d70a3e1b74009854906822724096813d11de135c65e8a7b14e523be3a485490a2a12fc9ed88f70e22159c0b48609093a2c744774a7b89ae32f43a486d7179a4f6c2a68a7a997b0f1c30a88ee979b135c38f86d7179a271442e852b0a4e08345774cab8e921454648c6270e212bde38f8af70dde2a441058c8495ef147c00986dd0a920d044e4812d0e3e1b5c5488bdb18d6271426e885d0a56081c29349bd937a0d8457b8cbe91ef1d2428a88f695ef2bdc54f4c8d8e9214647634af78dae185ca408b1e86c30d040a28360937b004c1a085490e4a507457b8b23197e169c009872506821524a0e8af727561b5c58f89bd104d31b61a0952b002605148e980ad087a15649ce48fb8dae23ea621c3c717f530a608e85a097e3321ca488c5c94f729ec29444ed992213b46214bdda5e61fa25bdc34100261524392866528391f1625f87c496570d0419b94d9030909b626b94a08417182c334826c83fb130c25d80ac80272dec1058013165607f4663945f18e92dee10580131656331438e8aa10ca207f46638b2126223252595c20b03fa004c5bd8cdb165614146504b2b802607f41058b7b19b62aa45c68b2b040a4c4a5bdc01304162f745bd871d164652da5bdd45f28352a6e5bd946915352f9636b8e290fd60c0c1068ae317c916d6a6285c288b316d49b7420b8416) (ReplayFast.packedGroup 6 0x13062608b149a33012468c83e2898313ec07681230982465c94b4aa18412081455044c189824e642738a1326b61b9c1048653248127ae104939089834e6407884fb01da048c095873d0e7e465c26089eaa78b0a3c10b53c18d5a0c0a9dac057241a071a9ccd2ef27264e629cec6e70dee22d43f1939328c54e6657e86df18ca1b742da8c68a72b1b7c36e8630a7271b7c632820915f931d636f8c7504122c029c8c6530b9222043f593cf235d16d632985b49d7b07742cd4dd589f6376c75e8dd490a7214c3de4ebd8ada15c475e537f88de375a938c41308363a9273dc5a52035326e74684171cf5318e36f86dd0da6318c64d8c9509ce194c9388c98a6f702f473e4a138dba284a9adc6df26b62c425b1c64d16c5284e58986dd18d203c4509536f8dbe2e729adc0f114214bbe36f86dd0c3a185c65141df8e7a1ccc26281df0b41179e37585e695974bbc565534391061f828acc34b22b20dcc127944ea67b0d2c994c72122f9348617a8d208a5f0eec297921c9d273a4c9e4458d885e1634896531984ba0cea988c2090b69427e38f8826a0c719842eb4f17895e1a5a714c4a51c51227e44f85c8988706bc62145e58c1e1792783d0631e2e3c1a831d063047a08e483a5063a0c6090c84f530f81764c3a10fc7310e5a0a7410f530f817e030c77d41c38ade070a826c0bd01724132980c04d01760aa43ff52f38e821d0c0c352c1804e007c00c834118114ae60f58dd2a427034c0c89212a04f0e9c21b9027079d4ade0208eae875f2c6c1d780109c0f142c70352af8dce25e294cc4a525694a5e39f873d03093b5637582271da94a1624a83f4a4e3184c5b15263804a042a66bc61d19ad490e10282071659335e30b861119ad48fe32b8eb09a9702cc0ae93151a96071a483c907015948de0188056a45b00b4037522981ae04128d3d1a71ba5488606b8134a42f0d140c3520fa4ea09828ecc49d0a663f628ebc1910379474628f814ca3970ab491445ef8bde1b428e4cf2b04c946ae209927e864f00b402b42f785ee0c9a49dc027004a24ea8cec159006e01c240cc8190f0145d633085d4a2e71d242d04d0f8182343a50ec9ef044e28728b8c5af0c46175a162c1f3058a08b28b6c49b076a0fda8b5c2c31c3a16528afc3af158115ce248848b0ae5457624886709a03013c0288318862b0c6418a804f1a01456e1668232a28f0cf429c853d093a0ebc178951c8b6b451c34f85b4a28f45b437b4a398db628e287ec73526750ef636585390a7a0ef45604315862a0c640ce8104888712742214ed388ca3b4a44bc4fd112e536c97550e7891a12242489146a187148c81150b58346052a0bdc17b2685418633182e6a03b1f54412501983ee08c27eac5fb1b25378601780d502ae02e409a8de100ad3f361fb802704612cce0cf84f31665349e2098d269f6303540c781349b0f100c2288d869f5f15b40ca93a49e9f03849b04791805e1e421bec38906fa1d1a2bbc4b10aed3c7678e88089e6f08248aa495f8caa257a47fc545028a0d0447f4f1d8fe63bda784c0f112313bde17a832689f3135427c41bd817206f490680569db31c8417a875c9dab0bdc1a5831491f701fc47d4b178c9a2c5a322c74d0c893b1e33193d4816b02d499e4e9b8e923eba74cc41b2745223e2a2888e9aaf19846ab4b1d8e4a2c72745d1c3002124ae38e892a936b013c931439781920e5a23ec6ef136911ee23e874108f539f61ff803300ad39a636b8ef69cbf1b6474c4e5b85c60b840564133826625e2728c0f125b538de02383de9c5f475c96d4e298586493a62ec64b0caa3172713c2a505460b841344e2380ea4fa26fec06300d212026f3c06500d214f26f2cebf1b4211e2607c3410142028c1b58c0e9bc348f43b74d6b868a07746e44d5d8b1a00426abc5b30422175a0fdc1fb04d1346e0a180f903112bde57b8bf499b7428c11c8f36999f02a469a8010997b069c54e4cab84a2389a13bc25104ed2f564538bd50cd53236390871d1791321e0328067238131c639c818a98db1fbc0c34b4d80d22d32621c1b5066d087e4538011043e1d82614cda70a7530361a58acc911f050c4474c0b8e8e4c040c34bff8aca14ea5f8c0490ba90b6616c824c97cb029c9104bd5a41e4a141378320979b00e468d40898d9a07bc0444b7d835a1fba5bdc0231bcd2dbe0c3818b00ca2c7406d92af008e00445a6c3af00512d2e2c685b1075e176a599c0d3020910b61638268843f087c2164b2b8c7a095258ec02700461c8c3f7921701522c6e90f8010960f1b6c9e94aff89420fc257bcbcb06962e52477c54509c2050c4778ac10a7923be2a288ef0a7211140a191b095e709b4a4d8c7095a700bc02b49c58cba09f2435c9c51e0221ac82e4acb840a092a55dc2051001299e535850b14cd29c65388aa50a122a3a53dc1b30251271653d89c49573439c7a7823d21692ace166822e895b12b42bc4a9ba15641fc11c8f3e94f7090c11b8f0c94ef04fc0e4818494eb4f0457e850315bd29a67a190dd047a42ba522c18b031207243f74a3d80fe0e824fdc6db1c4d271684b886b1e4924ee18083b292631524a0e491181ba037c368490b8a361c420e9c1d32829149e293909704823c9247dc54b1b8523be2a28536912b01d40c3488f89c214e23bfd319113918d632a8eb08afb52c437b4527847e))) (q (ReplayFast.packedGroup 6 0x3dcc0c9945582263dda8e5c37123954e162f9916ca57f0b0c95f52e7a7923dfa6d2c0b900ad2cae15a8b2a86af3dfc7c786851f21041e76d8357020e3e24054840907fe51547c54357820e3e246d492e71ef60d5c2458489090e3e447c68f87036606d40d783b51ee63e0c7ba830f1db6207c12091bb1f1e1dcc9cc8d2b9cfa3e121abcedb020e3e246d492e71ef60d5c02e800100163dd40d581ad1ee63e0c9c28db886af4b9c7bd8da506ae3ddc0838f891b524b9c7bd80a928b23e442f98d931f0a519c15b82b11f063df40da82531f1a39f49a2856f1a55519e05494591f2217cc6c98f85020e3e246d492e71ef601440c69465a4e6516e9058e7ca8b3041c7c48da925ce3dec028818d01520ae48f2d273241639f47c283ad1a150d5e0838f891b524b9c7bd818d034a068c0d383571ee536a605e8eda9b4b09047c743579f063dd48f282b7061e01744da41079db64b9c7bd81071f063e046d28d8a820f51647c792e71ef60634054809b014e0adc0838f73035606cc0d28f751f1a3ddc02e80b91b523dfca2d94650f6a0d5aa32d2e71ef601440c69261103a3e1c2488f9108360ed49b4545b86de36526d4d2e7071708f47bd4357838a15a42b684cf08463e2a083d2e71ef60c3c0c680a90136029c6998d3128b60d5c0838f75035e08f47c682391efe13cc7c08f791b520e2c7c5829108324d3aa2dd2e71ef60c3c15b818d014e1e7c188823d1efe36541b7835aa8b34b9c1208f7aa8ab37747c25275a4ea09a2a21c0bb1db550fe1168f7aa87310643ca52e7a5ce3e3c05394378bf608ca973d2e71db5508e13f82e8a5cf4b9c12381eb1ef1503e1b480ad0582503aa10c1b10215506e9728f788c67032c3195415890e0e9c21b540f8d0a3dfaa05c6831f1d501e8b68f86a8073e2420d8edb04923e3a9fec27f05cd4fd60c982ad10394fae02f82b324e546861d991a0a7d3157c9b64e79833e066c73c53e79f1e091c76d53e386fe3e029efc10b1ee54f761c88f80a7b71a1c7c853d58d0e3e22297c49d0a5d463e7be918f1ee939e673c8f72a7a71a147c753c9847a3b6a9e2c53323854d661a09358a75b090c7bc539d82263ddc0c78e79a32e3dd22f8ce791ded17ae2f885eaa733105c9b4539397de2f1c1a58b90a6df2e3c5f5834b17894d6e2a58478a68b4d147fb84511f114d16229844d1f0d0e5602f8394a62305dc96a49af816226ba96ac03f01f9464e41a8433086d416e02380fc9b33065c8dd87a90f7604146cc81349e0f1b749d64c7589822cb636e8b2d18ea13f42828b0898eb2cb436e8f0718e92cb636f86dd165a31d42808209198d2cb636f86dd09fa14145964fd789460fda785c6dd063a3442783c50116493bf636e831d1d192ece021936e94d329a484090af04723d0a534ca69048208ec7804a69a0ba091c78649cd8a321c424d8c52714d1158e2b18bff015926ae073814a92b33c1c4d8895913563c1c4d889591dfd270e5b68bad06962f6a4ddcbb316f20d2c5ef49b19e0e0914123823b1e1526ae11f8efc934b006401383e289871b94261499d896215e24c9c4d50a0213aa4c4c0f123510da630e8369139a01a403289931fae26244ce89a50a8614ea4cec369132626741b480a500420fbc96a9192933b0da44e1871d139a26c436c84a7133a416c27e854f135526264e180a500420fdc4c4864f0e3a26c4052809900d2008403284cd09624c444d2853f0a760fbc4ce84d30e8213f494883bf079224bc4dd531180d210bc8a1854f13393f5e05280211fae0fda96ac06900c60f5423d4fd786d2270c4c989cd25aa153438e89b10db2416c7eb940d133a262427e8904a5ab0da48c94bff814a0284034806517fd0da6052802106d20fda7ebc0a500420fba483c06300ce1cd439c82a2872b0acc4da4369814a00841f786090f464c4437789cd014a028c050809900d2018c00e80650c12146c38887171fae0da42b287370e724b5429d89070c0e16bc9a28a4503c6185c1ca534580c6007400a806501fa04640c353119fae182498880a500421ce428d88c0a6231bbc05280a30042019c00f806523821b3411693de939b029401089cd07de14a41fb52ef867a321a8bcc66322f148d61168606a0b7192c4e14c798cae48d24acc2410492091c82d49458cbe31e41ea8dfc91d71f8ca31439580c601940c0894511d60e544ac529782b206fa920c0a5014215928cdc06700ca466a8d7c06700ca0cfc19c519b867a0ce28c9c61713753f5e05280a30cf1398632f8e6099e33afc6d0847e9937009c012830098d3197c2ea4c658e3a193c4394aeb8c9a2baa631c61b2621052619f814904ba30220a4c029029254725dac6df27892c3e36f8bb51cad2be658483c915f1130626086dd18c62c3c57e4c63a5de319427386df0dba318c65182090dbe1b749c88ca298c713042858c6298cb1b7c36e8c6518d12c4e299919a95c302f405d8e5c9427464c30344c189822c4c0898cf115c2075c9778a1309ce4d6c10491ae965b082463f4a1395c213040eb8a1325de2cb2632cc65272616d2589c4c103c21b7418e8b12965b4e745b04b218dce3f5ca314b1389f64d12570c4c103c213ec07686dd15c20c740934ae189824bbc36e811315fa2c4c273850d19362b82587d3af161d28fe5968207147d28ee59082071475227e32982df113d) (q (ReplayFast.packedGroup 6 0x3de41468f81283a0c721c5c2bf0bf63e4a188c7631f1e125420d838b1f22041c6b88f7d056a0dac74c844b00960c44231846d1f0e3e14247863d074e10dc41288670ce11dae265836b099e0fa63318f1886b70c3c9ef4357858a4b9415143119a6634c41c98f808097177c3b18f8f00960c4475f83571f123a648c1849505ce0dac6e1435780964f2c3b18f8f0096088c7c885df06223afc7c38edb1efa0d5c8f88f8486af18f4253848f00660ffc9a290270b7218b2188c79f1ef61d8c7c7804b04463e4415c841b082e3e247c28311020e35c47be85df22da3e242458da91db63e1c9a283a70c7a10dca2d88208623128424d8f8d1f0e01841ad404b8f3e3dec2ef87631f1e3b6c0258d7d05d23e4405582a705820af46c98f8500660c443168ebf06ae3e2474c836b0cbe12021abcedb07fe4de2188c7631f1e3b6c1fc841b1f1236a424594671b4a0d5a025c79f1ef6177c3b18f8f020e0b843b58f890622012c7be805f05620d6c7c684a112aa02b21adc4171f0a3b6c73c919280971d8c7c78417011e041c13f8d7100960fa47eb91b086230b843b185df0f3e3dec3b58f89020e3afc3e184a124723e347c3848700c236a41b78edb009a0ae49f18f8303424b74188822706b51f0e3e180ac8ed7177c7c78107092a1dac20d87c380420fc23cfc5df271d0a7e161829e8ec73b6c120824728363dea2f7cf7f1ef20af4a1144f785d209ac5954499a71e12847bf83f7004e2acc9ed438b89323b6c2f78f7f1f1e0e2c04e84f6893317bc7bf8f8f0932041c12c82cd0bea3e4a33bc3ad273117be7c784991a6634c406782c30836132c1b58f81019e36541c985eb8cc60ba21b5c4cb0a8e133a1abd3dd1eed0cae0ca92608647033c95f4263a3e64eb209cc49d1625024e0118230811f04e47b9808f01263dec7c0830f1f063b6c083826327923dfc1bf836a84c70b046c540938126008c30185fb25e20d5a049c02507ee04e47b9832b01a21214250849b092a3e347c38f89033e01846d491b9092a3e246d481391ee6013c24284a11f1a067c195849b1f0e018440e876d004a13cc1f98f8b082a3e1473e8eda811f023c2508f8d02723dcc242819f092a3e246d480d10656126c7c380611369023e01283ef012646ec3b98edb011e3dec1318f7f28860c8c7c494431cfa09247c28fd51f1d0c8e20d84131f1e4d8c7c242638046041c13182bf0645023e76d809323761dcc11e85eb1efe023c13145eb84823e3c20d84171a563e22049c1391ee600940838d331a6217ac7c185ef012606440cb8f771eea039c07483f70cee17f47c4922b1f22106ca078f8e8cef098c7bf80251a6634c41fb85fd27b517be09c8f7301a2040a2f5c1391ee603440ce810284c704e47b9804f0656034401285eb05860afc16082bd1f223dec7c18f7d033a017c13192731b523e241f7841b1f1e178c7d587630f3e36e22f5c1391ee60cac0688025003a041c6998d31015a1dac05780cb1f123b6c7bb8191020626d48dd805d00021dcc7ba805701ce03a41fc840b236e3e3a191c55724323e42131d29b19d63eaa09cc26302723e441618f7f059a09669e48f7a8273098c07280e31a6634c42f78f7f057e3dec09c8edb048246d47c741398272098c2f78f7f057e3dec02880e11eea17ac02e832b0fa64c847c08edb0172515209cc0e11eea098c2f78f7f05823e0c15e8f7d06460afc7bd81e90bd602ac19580d1004a49f491e8259027218f428f921d1f0d17be9e48f7b1db6008c07180e51a6634c41248f8f046217e42f745eb84c602ac0708f75003a063c0cc8f771f06496416593371db510ee18f8fba84c7007408385eb015a098c7c1843b1ef63b6c11e8f811efe0dfc13d466f8272147c90e45eb813e098c7c1843b1ef64f247bf93e305d9098e0708f7501c6034401183490f8619bc3d485eb094a127c1318f8c8bd71f0c21d8f7b01ca038c6998d310cee17ac7c7900584823b6a33bc6770f85098e7c38fbb0646098a337c7c327ce03847ba819908763dec028805d01ca038c1958d331a621ffc33784871f0e17f48b6466f804a038c07287c301c23dd40cc805d065610ec7bd805127ce1ffc00e8107090a02b48028f8d1f1219bc97350059a6634c42448f89019e17f480294031efd4f9e00e8107015e36a405684991f111f0e00e81070f8602bc6d480ad092a3e22131c2631ef91f4e24794068f873e440708f7503320d2421d8f7b00a2038c01182631efa07a419187c3119209ac76d823916f63de23e1c05d065603443e9927d0f524c8409c848f0a3e470c7c3426384d2419413146058bfe1814368432b854e008c1168025002e00747bd82b705560ac47c18f7f1efa3b6c3e1951706620cac9bb82391ef11f0e7bd82ab1efe041c00e82a727ce0adc7c180ad05623df401187c305c60d8a9f3cf7b057248e62518f90a32701342448da928c93f5e01383f722da3f5c1f9848509423e1c7c88f8d28163dec0f98f7d0c7a4f9c20e84171f163b6c7c292390ad60e9c8c988c6a7cf07ac9f38f78a81712847c684852816107420b8f8b1db63e1491c856b074e231c41a823908663de421b81ed0c7a3df2a38c41b1a2d155e245848f1f12155c7c3412f9b5234cc6988e7d1f0a0ecc02b83f9081604bc7c7546989160aec939546780a23df402f876d103a3e04a2ccf83033a) (ReplayFast.packedGroup 6 0xd2c6c18ed496c71b5c5b1537f89621a5a98fc6d5263d4dce312926c9e3b16bc2f743759e3a0dd29abc31d02490d9e3a28739092a0d9a9a3c22f046a0afc14d415f8c962cd2098c13101e2057a586cd5716194cde4fb80f116d934160248d04981b303456740eb81d61162882c0b300e50bde1a582f6a1a34404868868722092b4617a820915a138be3258c2c82bf38bc0af530184d20a6a97cc2b70566424a183d001060d4bb6640945d14514b9e36186bb0d921b3c93a52dd81c6508295fc44f135d4ad63738b78a5531bb45ca521d831e48726f0c18f1bc139e60198e78a5370d14a7b42778ca209da10fc725043d4a5e02f9300a33b02cc8ce48ef804623ba711c3451c452dbe3928b6e83b716e40ed525f847a497a91dc44d28293af63a68ebc87d3151c1f44bd5a4762f52826c0bb209949fe058832683bf145c0ef4ed389263b4a934c49f036d3ec60ab8fb0981f00846074cab82ee32aa675c16719d548260d59208a4af128c39191c3256a0042926c0c926fd491e20d86308d631b6435846998e3e1a62713c3431c4d2b463268ad08d471b6c3514bb98e3e2ee291cc6d9288123be00b88ee96df1cc45b74b558cb62d523edc65b0fb5303e00a8c0e8f8b151c3e24a778a8a29da80fc5b1203d48c63ca927f08fd48b60628dd6a457104c2645229818a4d5a8f3c04523cd48760599296a437065c9145219891a11342b7936d11ee231a903c26f24594796249934686f70dec1c38746a3b70b2470751b98a8e197c25f83d508f1466e16582329d270f242858e92a3274fcc37d4e4389aa390a406c1bb1019463e16884a70d2d460e00990618cc63f02813c6d510e5401667684249faf189c4a54b138caa2c4a6acc1d70a9214648b947c38e9a15241a28d590f853f5691886f69f7715248ed492181da248275ec5491d79234e28688d29f27198c71e4f918cae209a7c7c6df25f1119e31384668b9707c42e58dd282bf03c40af4f8d99c619a46724f8b8a86197c21f83d309013e265ed80f113fd3e1e036916704f93e1602f92a89f07011c1f14f8199360ee2543c611150d3dfe104947725d13df62e7862c9cb31b6472c4f7b8dce3de636a92ec8c6b12c431a4f779eee2a422e1c2090b853dde27e8a988b871b6c437872910fa1fac9e085c2893313f424c4f758ace05141b64f73832206fa332c2f50cc93b6e38e93c28beb17d48ad4151829605440d78536820f123c0834e9987720fba573c023004e51d473083e295bf2b9c56ecadd07922b7a6a1c0471a8539f62418543243a11ea73cc4031ceb3ebc9068da49b5303543c84d91891a486a6c5c0a924d135f60c3803f0309358e0228041031134ce04c80a103c534c641386a50b8134ae32c864f19b9342606d814c99e700fca244ceb81b6068c0a64cab818a31c601f808287d31acc35e83e88b8b08242e28308962712c43474ab38db645f251ec3470309171646e85c4936b194c63149558caa4b4a448c069093a4932401c65319911f4e36d8caa8f871d341a28e748f3f198c2654763a5323a3a13ac2750bf3149418145ef8cc2176a2c1c0d719e5155e280849889ef03e48c2449989aa0f24274438da32e06021c5c71f0db254c21adc66314790c4624481a110390aae167925684c711a4a654259868a0e7a114c73718e104be0608d90820f0e9c903408f818e0a0c923404b88d249da005c00b1db6012c7bd82ab056e0ac411c8f7f1f063df47bc8f8106fe4ff2025c00b012a08a47c182ad025e3dfa005c04b1efe3b6c11e8f7b00963dfc0058edb011e4eb2025c00b0096027c04e8107019e155c7c48f91090e09647c38f7b076a40146848f8e84b312242458f8d1f22180c24c408f83d6012c04e8edb045e023c7bf82491fb63e3a047c04b013a041c2ab86031f21002e005808f1ef608a6025809d1db608cc8fa8f79048e17ec7c7408f8016023c7b9804b015e027c76d804d047a40147bf8f8f1f02033c065837f1f123ddc0c891e500be01748c7400b811e3dcc02580af013e3b6c0268f83033a08a47bf80cf1f1209647bd830f048208e47c7800b1ef109661148f7f1f0604be76d92e51ef200c4025938f011e3dcc0678f89033a02bc026824725e20b147c781f51efa17e49f5920b025d08a676d8243047a08a47bc81eb1ef508a6025809d1db608f4a1f41398b0604e2006c1eb2341002e005881d24e626d43b6929b001a39f41148f850bbe364a005c04b019e3e240478f73015e3b6c02f800b1efa040c9b991bb1f0a1dcc73e422387f21e52047c08f020e042a025c04b04b2012c11182cd1f224f5411182cd1f22012c40193d28447012c1318eda80973dfc3b18f8f00963dec2fd938e80970c447c48f7f020e13dc025848b090e3e447c382c31121012e27b8f811efe041c0258f910586088c056838d06fe466a025cf7f00960e2c7be82b106223e246d48edb009a17bc02f927325363eac27b808f020e1e7c7c38069015a0b041ad8f828f3f3dfc025838b1efa0ac41888f891b523b6c02685ef00be1e34402863d0ce117be7c08f7f1ac6516227bc38b1efa07a41588edb1f020c447c48da91efe013405584850942126c2518f8d1f0e3e4427b939d033e3dca27bc05f25ba1f5427b438b9db608e42f743119efe041c3b18f8f092a0e2c7bd83110836133c1b58e9920c20b9c76d8d330472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f478d4351907e1b9c36a84d5132622ac17d80f4862f512c57e8505160104061a88101062d194638e865094ab192c43947c58a92075c28b9357232e06140c087390f8a166c2d081b3244a005c08547678c3a1d9ca748a54a9170824a31518f8c96463aa18c5d324d51d9e37394630ece08dc8465427a8ce49ec89853f58c964e6e38e9044a5cf0a8ca1382a4a55349ac5a6835aa31f1c749d84a358412081c51a4cb7a31e519a34fc61d196632dc34f8c409db312d430546518ca221ca5c6c0b1171907462a081d098cb1b6c6324e718db63b62494c9291ce11a7e285869ea40f152c9cd41d9868607628d7c6e52551451e058920695cf007c57341c38182070a730cfa31cc13eee3a68fba8b83194c2e04e918a8a3a42477c02511dd2dbe3978b6e9f4716c4a704de780ba3e8a6ccc32d25cd34c636b8d308b1b147c2c64d879bce451a4e6c7491399302606b8d98971b00e46c34ae780322b9a538c0bf27e904be0ca812e838706540e147e58e421f92533ca6714e105268d781489513546c60445e58dd21792535c6530c962e3252ac34b14a9299e5338a6b0a1e2a22360c6c129153e8600d807d008e50c21d9c3b31f41541695a8f78a0370efc80d45758a8a499474881b900f215d42a68e70a983026ca6055018e6a1ce414e42ef851e0bba9e4c12927925082a62c5170ecb1d343b245bb8a0213542dd54838e9a07843e2544b8a16512a9e4c12b01b204a27e9c6cf0d863f4c9e45479a98a142ca41545f884a0fac1f252d9a8be51e25c1c4d725b12d9e5c1850b16cd532e5c4850b16d907460e894caa94f0cf4a5354f78e3a2e4a1b6c0c706da0962350d4f70d4153f6325865714dd53de35384e88fa719443e954ed88b2181aa75c7210e3a2952a72c3471f1d53861e98c689c5f195471754dd808201140c554db8b5e0eb4a794a7d8cae195453e51cf8a921d348e754d98cc23c62a6bc64b0cae2aba62cc64b0caa3162a67c71d19c146e68e191b8883f24fca67841f24da1d0439a893f0b424e5c2ce54cfa4da1d0439a893f08261682a63c027298d2c363308b0ca98f009400d91ef0cc2531aa66c09d015613321c7c38f0b39532e2ad859c97ab2f540084aed8a162bb2a63c3690c1225d472285d4975b1c845d654c598f6141463540898d9a02242eb41e3813e02a40f153ffa7fe2f1264fc5410e8d31f664f8cc31fba31f25e0c721178153060e583450a8a04fc6be8085242d204e04d8812a97f010c0c54bd5826e2f52a5ec3ad29e152de2b281af0a79502e14e940b05413e1e0da80ac894b129416180ac8cbb19747c354b58caa427aa55c71d19b92f0638e8bc0860f1354078830709d5529e1788c08a94703b448c8b34a943151c2d0549f868e527603f854b030d4e264da8aee84b31d340ee82588f87077449287c31d79406e2a59388962f1b5c80d487790ee222458b4daf813a36ba8c5c09d231537066e0839ca9371a1c7a24fc58b4a3dfa7e1d49b1f8a113c2268fc29f8b441c2298fc4a9373f1c88984512211202e40592fea31f463c9355495a8c624640ff80ed230a528ca335131868e44c2214c4290539524664d8e98a9171b3c74c54818dca3de2442c88b11094f2e0dd92d09393209c8ea9463123207fc0769467230a0b444e449a1896226829cdcf9303b517860ff85e086e70dcc12782d1131d1a8694886a129694d76331942a8d3f0f24749869f0d4221fc9ae5389868e01fc47d8189084e53aa89fc653180a4e62898c66300fe0a8a81cc50b2761307689f91310a4640e2602c71d1849082e602820b18393a461a08e909c5b18441138e2c9ce34e6c738825d288149ee06593ca8bcb16a42f250a18e9a0d1493d4e25846e341a6ffcef91e8215bc79e41c79a46389411c8dfe8383071c04581c09f2f3e5c9c446b189aa1ac279ad0a104723cd2a3ec51f026951ce3348b34a78321e43f193c125d1519e1a3807f0cc60a92a32c3470cc224c290ad21524353a4e32c8e92912b06540df468f8dde1c52305c64b0cd21a3a2e0c5a50c1617020ecc1d9112920b6023882ca41f1b44199920ea5cf0b1c9734b9f896a12c45cf53f9a0d21c3c83953d187aa31a2348d239060a1aa435793f88bbb2a1c44d86908bb318a42ee86290e221afc2ec45b38b6607ac2eb4aa1889e0c2a51dcaa114752c0e31e90d495eb01949e84adf95be2c0c1e18af4a6eb185c9ba5143891612442479142a8bb0f8c1ef865f24d9414e0c8819d20a53e8e02d80611f450e560698394a8b70cfc19a545988961112a2ac63d2475512630b8c54a56b1b9495a52a7890e113c25b92a700e551062709440a887075c2a48a3ca883137c014543fa2421a1c86c40eb8d9603aa1cac19d0729508e6ca80ab27a9506e06f93808ec71d8c0085415a702416c2ed540f88ea375aa05c0410435501e3908bca84ab07a41588254a8071b6c078933094a7017452953fd89e6486a4d5c1ad065e26aa9f9c09b0152133a9f3c54f1821419e83386f4a7c70cf419a4a6b8a1a142c5354267840e099a9efcb150a022c2a9eec5410ab214ea82cc18120b248229edc05f055249ca9eac0cf099d3dde7bb8a88a7a706bc24e91ed004a487a9e4c6c30d9a181a9e1c07f0cc650c29d6c6532731199610486170cc9127e24f8fd8a73b19544624375825a0dd29ccc6170b8540068008fce9b07) (ReplayFast.packedGroup 6 0x1174503861d0c5e2b149d490388c5f03c4a29931f0e3a2e1222eca07001e187437989f513ce27bc325850b09621bec3179387116a22ec1a1866105a220ac3b4845d0c164dcc4f94a078c3a1b5437386f7116e281c7178619104d281e30e86e70dee22d43f18a4b1e12281c525861d0dce1bdc45a87e31e12003c523874d116e0bcc36f86d529ea4e6c4eb83430cc2323c84f8a16948f18743738a471c5e18647bc4a478c3a1b9c37b88b50fc6292c7848a47140f192c32a8a06948f292c30e86e70dee22d43f18f091412292c30e86e70dee22d43f18f0905e622cc3f68d01117a21c445d8769116e003c1b786d52976287c4768a4694972cd4325861d0dce4ea47bc4a478a1615ca519c65526fd1a8e8c78b348ca3189449f462f94fe1b5437d88b50c5e1a8c5258c65148d18be519865116691176152829d00d60b1422e862f12b140ce37391eb29d11a8e10286a2a03741fc79f824321b13db607889f69ec3143430c8f7b16d9320e15c84f48c8704ac09381a502151086210851c8bcf3134717864316d2179c6414f1b96ee293276ac74d191d397e32594f899b7336c83c4c7f8482427229acd950a6a0d6a5ded4cd1b291f063e0825494c30b7c5304bb18cae397a43bc87726392eae5de8bab09fa2ec25e1c61718fd0bbe02082ee954b135c45546e3a7621b8c7bc4885885e2212530c2db14c12a5e30b8bc2951f2a3c54b84fd154903ae36680ea98ef081c63b48858c8222145434b77a55e51ec5434b6b96ee2daa765d41718fd2dde5bb84fd170d3a4e08581229cbf0b6c7ea4cf38a964f0a617c64b2765082e617820a995732ac67985a096cf32b42808c888dc71b8c3738b669c670cd40d691c0845f02ac117436786ce0fd2703ca7b270536c60f194009b5750cc2404d1382160482650c0ab285d327e39191bc89cb21bc72f929110fa139262acbbf17ce0d2c5c44c4da7ca3222617cc2f18fe0f0c1e38c54985f0f141e38c2e977331345dc4c998caa194c62a4c8f8e46327a63bc6d7286931be9848cb898db067c8194c538cd23362589ccd31982153c65743af8e5e1c8c3968011075e2c4a4c9c99312a5312e74f93d4985b403c880830f215119f60c7819104ca481433e49c58a9611bc9f98c6c80db01b44e24c19847242ea5fdc5231ec12ebe5fd8baf081a10042038f5297f72ebc5fd840307f63d9a5fdcf59081244da5e0c02507c52eee24a84ce975f2ebc5dd83fd07fe3db25ddcf63080a452a5dccbfb09623062347c74b0d1d2ebe89d913308163d52581d2f124660e7a138d05d1f6e09c48494993960608f44c94b03a18e2c0c86f4ba9a7920e72589c4831a692c062fb8e9895db4a949f991f7099d2b0e22989ae947312549ea49b9877246c474c49a1859e4ab24cecc1527ce306a4ccc02f005a002a4c2c0b90389260678f8f5b0c7a3d4245fc4970b35220e0678db08d3f1a7c441840b07fa3ce2441cf4307fe443a41ed11b222618f4864476b8ed60ba23e2c88310791d9e311894a8e4f4a6496385988e37033426646a1878e0f6c9f0469fa2323cf420291088b83511c2e0408787460e7404382c11b5516f639185451f1d16ee0a180288aeb19545ad45078cae3de2007c507001e2e4a2abc64b0a1a4ec2283c61d0e3a192ca82450585b609da261d2b50ded0f06a6593b0801f4fd459a861d164208149fa8b3505e61874373800f265e0f044eb80f115190f069fa8b35001e0f04373861d09861bdc45a88b30fc61fb43b386e70c3a0bcc99780ed03ae49949d594d11ef5130e52f83cb8dce236a1e0c3c127ea003c59a86e70c3a1bdc45a87e311661fb43b394e914bd0f069fa800f166a1b9c30e86f7116a1f8c00994e91546275ca298a8c86a3019c03192c4801f003c9fa86e70c3a2cd4179932f1d9628ba17bc6ab09dd003e9fa86e70c3a381c37b88b5117e1f8c407800f292a2cd2007d3f518be195400793f51c0e1b9c30e86f7116a1f8ca5194430dce187437b88b50fe604b417b93f50fc6528c41f88b70de61b543e28507213e0d443508f7b078630121a8cba9028a31ba007d3f51c0e1b9c30e86f7116a1f8ca5188bd10e2141400783511896261457683c10e3e1c842ab8c4086a319541a843c18cc21b9c30e86f7116a1f8ca5188bf101e22f4438883f0fe60d1c2858b35164207fc8ac8b0107822ebc64789990ae90f0626a8a3925d50d46282800f0cc21b9c703861d0dee22cc3f688b5107e4fd41a88c99152614049758c17077e24bc59a8ccb1642539c76a81ff28ae2eec2ed8545028a0ef21a8c6610dbe1b9c30e86f7116a20fc9fa86f30a162cd459094e70d4207fc38d83bf0bb61b2c35f85af20320c7470a82391a25003e28286e70c3a1bdc45a883f02aa4fd436a84c31306314c61d8aed1302135497583cb07821a7c39385bd0b760d4400788aa8d3f1b9c30e86f7116a20fc6258fdd01da2cd4625898518a61b9c30e86f7117a21c4a738bb90e421a7c2abc575174d130e28286e70c3a1bdc45e8871116a20fc9fa85570a163a4c4dc8ca11fba03b44ce937d0985155e64c8557198926765e085751585141670393f518ee30b463385051c5e26822b9c4b10caa2c4c4ce8e330d2e15cc1578195245d381e9fa8bf29603142c26b8e07147328e41df85a30bb50bee7e7935501da406a007c2fb05f2003a4c9cf3b1e8a)) (q (ReplayFast.packedGroup 6 0x53a2215c6110855149616d85249ac331e48c69168976318745d84abb8c3a2c82356c6ad25d11496102827784ee149455d427b84f6358252ec2df05b62972109c213042200a2781c99900ad2ae655c8f030492090484c4f039e4e08fc7874ef7818212dc0e2865505ae45f251aca3515ae081452e4eef8c46418a773c06300d211fa76ccf3b1e82148c7774e7b9626184c637cc6f194939c66d08bae9cd7187c78b4e558caa48e2711c795250a47c423c4e1da9220fba6d5c6db266118365439343123117a630685a50bd123de6ad88f726d9367e13f82169b0f17cc924476b8152026c0538d9508461daa6adc487089a231a6a7c81126d9246e02f891a9a5700cc02b937b0172412a680d30705824bda148c29105cd32ce1738d95019e32ca65ec0ab1c3932ce055879e996332f48324bc1802e2f0264dc2c128b51a7e8f8869e98db0144636420d8dae083264bce55260e0a82647c6230e2531de6ca898e98db07a41588f8498cb0a8c93d82a489ef3e8c27b8c4c98c70d1c331807f0a96302a626cd570052084c7304c418e46150c9ae4c3b81e24e9a619c64b19b9241638f854f12092ffe7378e6b1d61171e30785c696ef47bc1f94b4b8a96197c60546398a9618e258bca29165e03c464046a184121a82355d2910d562c5a272c6d709c92ca66d584c6964b1b5c1e384e496131cd43a183a2919b0f1c578487f8a821564a2693dc8bcb0d140ea88cc8b8f179476c44818f2a48c424044e589ca1a94353887f0b8d226e35286a7180a523c30a8f968bcb226c2f24ae3964a4ebc5844aaf98c20f24645445b91b6116a106cb63235a39ec59a820d155d2b162858b0a954b194c34b4a8da71a4e02525c06500ce018c97982a287af1f8c3f987d480f7152c03d83d6948f02cc6a74a1782824702503c41d0c0d27cea1687ee93df488c1ce446d88da11bc5b791ce93db0fbc68b84a10c8926d64da8c6d200526d60cb819b2021030e06180bb1e79248669188c31ab5233607d88cc911b009c9f747d5a5b6248477b465b842e186a1f1c65b18ed09563ea825480fb01f41f1464d97ce2f6c1e0946c8c27184c326430785e60c1a326c9b5111a1934631488d936a193438e888c936b26d459a49d793ae117454649e7844e2ca24f2c3c909dd276e28f91c483a31d340e844d18e561cbc391855d0b4212fc2688011097a4a8a1c7c74d071d241632a8904939f1c7c6cf49a1a59e483a2c6c44b0b19199632986649253062c06d8b7c8b6b08242da490785b6197230dc61b136a0c6447fcc571a5652aca0c897c8cb337c4979461b86322cbc30d8afb16160f2432c93df23250f2e5978b8f07962ab246dc3c9078a301a45fc2db04f922de64d8fb291570d1464f45bd868e16f2445c41f0a0238ba42bc0b7254d189607d94be8bcf22fc2d044bb8e3a32b220fc64b0caa30ea1e8c4d51ce10f067c48ada870700441bf843886db2444a0a4319863215d41b6861d29ee0f021b6c383001e1b7c2a4874d06da0f443308f191c7a2d2c00889a108721d8492588a7046e215a1e8ca7f06320e0c00781dd29ee18741e88f7929620f66312841e86db0c641c1800f068a1b7c76a864929ee18741b68f7907a21944a5843d1a7623d845a9436d8706003c1a2874d0b7a530436f8ed507a2192439181dd063253dc30e85cf06da35ac0238f790dc252c449d841f28b90ef632588fe86db49dc04e836c8633292c17986e707061b7c1ec8661077a003c5a584bb12f222d445987ed116e473c18c85ef0b4616bc48386e70daa142ca2b8aa512510c661de86e7120e0ef41c1800f07b2198436f8a4b16961b9c4bc88b30fda22dc8e784bb09f60bcc379850b0a020c649b98c008633003c1df86e712f222cc3f688b5107e24a426b81d509de03b409180ff0632089c64b44bb87b212ec2f785af0b46187437386f51176221c45a888b077a19841c18347275622ac71785e7189a093ca278fd49157187437386f5116a1b5452582f307b212ec2f785a3115616bc1de84d711b631045bb8c3e925332cc5bb8cb089770ef437384bb120f38bc991897c89770efc1de861d0dce1bd445a883f25d64d5461983bf0c3a1b9c37a88b5107e13a435384ba91b71b9c25d48b780220d24846843924de492c45343bd87b20e0c373861d0de61b5437b88b711b6003c1de8c8d104e192c32a8c5e91ff19545d343bd8a8a198471183470b7a241c0a283bd285251d441694411b0d236e1c185450e46198436f8f19001d0f6652586e711b60f64a758a7f20890f6652586e711b60e0c009800f07b213ec7dd84a70e4a1b7c8e783d11d7a1a4c53f8a4b0dce187437b88b30fda2a7c09982d104b20d248468f03150610bc55a43d98dbe0e0c00780130e4a473c1e88a7f149618748198ae329cd0f4600981dd0a920d140a292f31afa462475790a111fe3eea1dec54511de2ffc0a283bd0bde0f641e8897512520524a8b825d036a0d7c9b5462f844e321222ec0f11dce4ee437a43838c3a281c2ba845d29ee0e0c7bc86e516c10e0ea7b857507061874317888d95aa3de2317c0f1263d0e0ea7b85750c3a1b544fa89db13ce0e0c4e788271ef20814a434383801e1b7c1a186611daa27b426b842f070622344f943838cc216bc9b985ef13ca0efc28695370705117650385750c3a11745b4871d078115d6325857488bb) (q (ReplayFast.packedGroup 6 0x429233dc3af215219ae1ff8f0c8ccf1a1c84b4639875e42a404f844b089e540c85345218ba634621d7c3af2162033c84b8f0d01923edc290925f005a02bc02b83f91b0d14861d790b11e1a027c04e852123564294202867b215d179613580728b7b19dc85745bb9a4e429229ac15502b2408c06d93508a43033c84b80c91f6e3c341d790b10ede4a042118e111c2a26c4253860912a9108e4d780b504d609bc82e91db21250ebe1d790ab084642b48d590a5019e425c0648fb7013e026c20c83ef1b2e1e541d2851f214e123c2288435029e1e0416d8dcc88470334824819501923edc7868491019e425c15783af215646ac852804d049242bc211886b28e21e548538dcb04d647ba27bd27f1e190ebe8d590a5019e425c1578f0d009a03247db802d00b6033482480af080636943b683af215a12440ca881c875f02bc06780c91f6e033482491ab214a3c3401684031b4a21ac3b79281212e02741d7902302b2451c037909304d6383a1d7c76f25021db48d590a5019e425c1578f0d009a03247db802d00b6033482480af075e29c440e90a30322401c070844708a2429c2998f4f241205548a383312125111e039807104de055492d9092875f026c04e8099091e429c7d6853303fa46fa1d0d02306b7465c803434b9b0235fc3a342638dbe18e212ac673224507ee0c4824f1c3106de1a583728287181c25181b6827f085c1739074826f1bbc388403789fe4bea004c6c501d2198400490630baa00dc673846f114e1e143468666817f294415040378e46470c5ea40098e5e1c8c00480370ba60a1c05f40378e4a00249df80e90e621c8c36486c50d7a1b1c225866104d63e5c1ea83d323921d843bc8051027e0a943358137006e117c34d88990f0a14840cd8c82827f11bc1418785114e1a1c9b4852080131b1476387310e4603a43308009054646642238263026d002639787230ba6002405fd1c31b8500262e9872301d2112c1358ce7017e04fc3e3918100221e0c8e4832106261e249648009074e36447478779104a18f412a413f8cc204fa05fc0e90cc209ac05f813f8e461cbc2e991c308f1049e33e8756817f339c3e3801123920c84453875706264b240c780bf0a42002431e848f18da1de2074c6df068e01fc09f80e9230a527406d812720c245e42de8b4b16fa2c7405380a9075e09a463b412781d246141a3949d01b6019403f81272262084c1e98f8b238623ea093c1270e5603a48c28347293a036c032807f0dbe050c10983d31f1623ec7d98333282247320a1c0e9230a0d1ca4e80db00ca04fca338143223a39142f783d3005209740fd4143a8ce0af41a380e9293a049c395813f0dbe051429a9274824f03a48c28347293a036c032813f0d7e3b1c09381431cc217bc37e83d3005209740f98df1001e2bdc18e8cda83f74c143f74143824e03a48c28347293a036c032807f04260f4c7c588fb028650443f7414381d246141a3949d01b601941098fa30dfa01fc7c58127027e04f4793874e824f1afc76386c301d246141a3949d01b6019409f807f2262263c1088213260a4aa47c58d9519361fba074c13f00fe152c1a38661039203a4955926b07423b9c1e981270312509c10882130282050c1ad942501564b844c741278cc203a493583d30a963b9c07c84f681d3075c093813f0b7627142dd81d7024e355c0748c4c824f152c4a240e98b7617940e4813f00fe152c1a386610dbe03e40c480e1028203a40a180e725ce325c679917f0022173431c86d103f61bfc09345e58b7627cc0fdc1d70a96251409f807f068e198408c8189284e084c2f28143028233cc1ea9401284602ac0fd898e93e716ec4f981d70a96251403f8347189a03e40c4814301c233cc09383d50a3927ce09f81d70a9625142dd89c5a84e179603f854b068e174c1098d1b19e516ee0eb813f00fe152c1a386df004a3e8c1e98f8b11f6124c2f286390b76075c3a745e58e4a291408c84388b7704fc31494012862509a27bc13f0426509a09fc1d5027d0d6e4f98f8b0b7504fe09f835b230a0d1ca4e80db042613dc2e983b511f50e4e392941123d904fe1ad854b0dbe01fc1a386612262519c0ea9185293a036c2f28e450bb60f541e98b6f0052473c9ae839304ba04fc3f789c528220e8209fc13f0a3a4e0a27bc4f706b701a404c80a5124a0d6c47d83d5099d13de0ea84f695130d2454447d584ba076a1bac6db0e4219549ce8b9b0e524a3c0dc87d486e70dd407692db0fc21f8c947880906e60c921bac54b00fe0d1c8c2818903720dd2348c6d90d211f563f587d480f7198c25c807b2551404625c835a917f195c45f42f7908a0bda45fd4e9040a1f9c22488bea00702e467e4fd581724ed27cbc6df0bb61cb43684bf98c9619545fc44438a66110a55ec3a708a2364455e807088631b5c2184d7980be35e27c2c51f0ab93d8610b8a3f1c092aaea6e8214947f28fc5554e8ba3fa4fb2555d243155528fe1048a3e946f10e492b8723146e470c09b4a37946e1de429082b900a21c9401388a7251600441898365085a0e042478321043e1d5c94481e90c7a47bc33e826b1f0928de391802724663a2a4bec6d5146e25f27a0c1b523f13cee37794fa9e4f096c12e911d03fa4aa278bc729290a3de2647c6ef191d3c3e2d786230dde53cc1f091f29597184416d82271596) (ReplayFast.packedGroup 6 0x37496a40e7838605541d790a900ee42b424480910136039c4d5814b21460ccc0d09093043a3edc06380c51e1a425c82492970ade0dc43dd8984843b02440e181551356428c073809b02960ccc8498077215a06841d790a9091202bc786804d05524faa0e1c3af215201dc8568489015e070c7db821d2092032c7869097055a15ac8558311022a401c22392210742408a223c02d009a016c3d4877d0ffe0b4c03743a18196425c786867b0dfa230a188c077215a066c0cf83a0855b02bc1d790a90cf601dc856848903863edc10e9049019609cc22390a484e7114c5ec8bcc843b01dc8568195075e42a42b780af037e01dc8568195075e42a42b784890f6a21842aa41c3875e42a403b90ad0912024433d80af018e03147869097209201342b7821d25ba428c09d8371055a070c3da87610622167c4b3421d875e42a403b90ad018a41242b780c7212e3c3433d80af013e401c7b987b9241634ac34d8687214a364c2f990b080ef024433d83af215202bc10e90490cfa09cc8528f0d1a5600cc3b6876f0ee6025c94087bb10d2408c03b8bcd037a06fc7db8569018e46fc84b851f06e204d485180d70c6501de29a8fb7043a4124434902302ae3f9404880dd00ee4b52434c273214a19ec1d7821d1e1a34ac3b6881100ee0244854809b01ce05349b088768a6b09cc852867b075e08747868d2b0eda204403b9049012242a404d81590a6a408c85380e7029a147c9b6407780ee408c0aa8273214a024410e90490cfa19ec1d790a9015e3c3469580331b121db43b981bd1f6e025c3dd80c7037e425c2b48371237e428c28f92dd026a035c803407782aa09cc8528091043a412433e86cd0d861b3c33d83af215202bc04e8e131e1a01346958d8924163edc063807500ee425c4d08fad2126429c24393da84e709cc786467d832606448518633a5ba401a139c21d20920ebc854809f01360134139900703224e5c8558571075a0fbc20b869b0eda1dcc3ba87bb10764e9431990a70cfa14d60ae85348c670ebc85480af00c2121c319881c89ef378481142738122026c071810a843b08748528099013e02749279097013637ac7db8f0d075e42a4139844b10d109ce33d84f6843b026404f809d249e425c04d8deb1f6e3c3404886c30d9e19ec1d790a9015e384c70b845312aa408c6c489af02b609ac1398fe520ba037402291e7043a0e942dc930c92ab026c04e809f1bd63edc1d790a908a6026492790971e1a19ec37e89ae90ef147c43b46fd81221b3436186cf013a384c135826f0df921de9b690a68dfb2684849469b9e1a19ec93f867d9f6e031c4d844479e1a425c048925f10d607bc8d142af8ae23ad46d240918122429433e8fb7075e42a40639097013e0eb41f78417088d024615790ab1e1a19f47db80c520920ebc8548571018e425c048867b077e34ac3ba883b0d0e356c85890a7076a1e5469f85f3084919f634d8099013e024404e867d2092493c84b8f0d0cf61bf44d744f7935e09ac139826f20ba424c02482190ba613da40bc487214d1a6e22588768cfb3c3401682af2156024433d83af215215c46d2876f0ee61dd494087bb10764874811869b214a19f4225844f102d19f633d83af215202bc04d931500e212dc7f284870cf91a6e78682af215600b433d8da50eea20ec3b79281075e42a42b880910136114c5e68d5b262a1a6a29ac5351fc92266684902290ef0ebc8548453214a0244434c44f22be429a412d023102f4764853476186920dc4538813b12c10abe04883af2152027c7098e170ec242bc1578fb7018e17f63469096855f385c709809f01221d848579397075e42a440b90971e1a0abc34190b10b2a42941d790a908a6024433d80af1c26385c2fe852f214e121c25b85691025205e04883af2152385c709809f088e1d8620e8b011a6d02461d790a9013e384c70b90ad012215bc2b590492156032c84b84f7083a2c041fa44f7875e42a4223c68d215d0c9e0869006855f20dc154c67b241649fa048d0ad064e0aa485380911f6e031c2239096812342b41938f0d0552429c04883af2152122433d80af055e1db43ba8861107612dc22591c50a3e1552157c67b24fd0aa61d790a9091219ec3198837106a482c40b84330552425c06384f71f6d0aa615782a905a23c344d890b10cf60ebc85486090cee4294019844d074e48ec1e7824310ed18ce33d83af215202bc25b844f089a3edc85280c7212e0abc3b04327875e42a485683271f6e031c0628f0d212e18cc343868d088e42c485790a70cee356c85246339e1a41241d790a90cf602bc000c04d106e20cc905812f0002015a223c3af21521a1c34690b1270a42ba193c3af215242b4244867b015e027c02d8327200e013c0cf881d0f1a20cc43484b70896114c22790a5214e471428f855309e63774855432780b60ebc85490ad091202bc04f809d01320c9c82486331e1a425c026882514a60c44811844721451d8634685bd2161111e0708f0d005a425c33d83af215202bc92f927f0ede4a0422386870ec1209633d83af215202bc41984b70d0e497c3b0c453216219dc852432780b60ebc85490ad064e04bc37fc04d1e191bf6135827304de41747079092864f19ec057876d064e3c3233dc3af2152027c1fc867b21560fec92890a48d373f9433ec535214d19ee04f867b1bba)))) (q (q (ReplayFast.packedGroup 6 0x39e4985426f81b24b52083c333215e0da4157809502063c3485290a7074e000c1fc8b8d24fe02c4228876d135e4c34408826b0b7216fc82e8045021a0864824909302b209bc0839023212e42c40d583228667000c20d8102855f000c081841b066642ac157804514d10cce001841902050abe803800309f60abc27990ad092e0d3409442afa00e429c08183f91e1a0abc186876d24a6486c199430d9e1a49fc4d88a6919ce3eda157c095214a00cc08183f902aa2e347db817702da412481192151b49025600184130205000e00190ad012a12841a64095812a0abc09442d7818200b493f876f0ee64a043dd8071244e48742258824855f036400191b32159000e18690a5012a42ac854810307f215ac24482af02aa3c3405e800320923ebc3dc87bd241620ec93f9237096e105c7db905d08960bbc4d84003864e0abc0aa90a909120254855856b061a429408183f9033e13cc78682d724a60d3c0829049000639d2157d0a909120254855856b061a429408182af20920434803834f05af13cc1fc82d70753105c857434f89e6067c929886127fa154c811851f19d50b5e2b5884f0c3a1442157c195215203042448095215615ac18690a502060fe40398f0d009a000425b844b1bae3edc02d802d24fe0abc3b6836f05ae04ba000c195018220dc41c800124161eec93f9237130a3edc16a905d19ce425a186c095215642a418690ad0ad612241a790491e1a4dec73c877502aa20ec17c88c6869f42a418690ad09120254855856b021a401c279834f033e408c675851f0aa6218c1d0cf0d24164dea1a7c30d215a025485590a9021a401c9fe91bb0ee64dec786430d888e0256854810307f213ec08d811120923c348038415083a4294857937b0eda20441a790ad061a408c04a85fc869f4dec3ba883b0ee61eec060856f09123dcc463815505f10c362508675035e4fa48534095a6f61dbc40a876d24a60da40198191009a03040398e131c22385470b805d01ae486c40f86ed012a04bc40e90ad0916121c85890a71a7618041da90a3061a0d3c3aa81e50052011407d905d05f24d921a7c3a90756213204ad37b0eda494c40f877510761dcc3dd8033032201cc7088e15054e02541a790a31dee15bc85684a11f0d0d3e039834f25f2475c0aa81591f6e0a0ca6142f980e6112c2298c711f6d0b2697a8a6882070e84081811b2091040e23788cf1a2e0e842378111200e06440398f0d05924294019804d09f603b47088e15215219ac9bd8c110eda1dbc9298815095600fc63892d5277a112c068902302060174376827310220e9c91d936d079e0f343a885a709ae3f3c17c88d6895742948548fb708a61e5423d8bfc88df3c3416490a502aa0ebc854846f1b123eda237c66b02aa05b4811805d031e03040398f0d009a00cc9bd81bd0eda1dcc1b787bb037e12ac40e82d7854e0b5c1769096875f01cc5dd43a1859242941d783a1088f42a41f0c55d0a3e3c349bd876d10224db4853849d069a29ec2b243afa15a42ac16490a507c20ebc82443e1821a3c34803840309e630421d7c2c9214a01cc3ca90a7074e12347868033080602e402b899d0eda147c4089219086a42a422584c88743125c6d3834d14f50cce9de90228593011c7098e17173a0b2482d91f10b5e24443778c012889039e06f80dd075a384c70b80e68593011c1d683df173a152c4a280f9008e2e741d683df00520b24074833310d62b9c82e90ab00e60ba40558d931e76299c1028d5086670eb40398d0513620f8417442c9808e2e741d683df01d205541649023272e044408d90ad136a3c348039049017230241888d0523e2147437794da86231df405c804d00ba112c039905d15ce467412186771f6e425c858846f1d5a0ba48a182a70ffd0b260238b9d075a0f7c32f806501b63914a0a8047173a0eb41ef865f0a9605b491842ad89e6349485642a9a6f61dd441d8d5b04e71e548534261a6f611341d392930edd08760398493099907e6164909283871a0c85840e7a36a0fca048c115200d01de2458489216238a4856407381ce3edc78680c7212e01dc856807320920ebc85480af0296424c048828710d5052e0ca856f09124a5c3dd93528123039c7db8f0d009a031c84b8077215a01cc8248195075e42a42b7848901221b3436186cf015e027470981f904c226841969023214601748e540e780ee42b40399049032a0ebc854856f091219ec05781c3096e20e43dd81bf02963f94039904901ce026c0aa81591131070e1d790a908a618e4852414b875e42a403b90ad00e641242b784890cf602bc01a815d04e6429431c8bd900e101ce03b90ad0122027c04d809d1bd6032c7db909702963f940e187a700e609ac13786fd2126408c0cd81f904c2056c06a8c1280e7070c3bd809b013a027c6f58fb71e1a00b407383af215202bc6da8aa100e64294853844b1fb1070e04d809d013e37ac7db82a91e19052e04d809d013e37ac7db8f0d005a032c04886c30d9e19ec1d790a90132384c70b80dd0296070c0f791e7074a26c410d82150b72174c13590a508a636d440c83ce8387032c435414b81960ab2073c51f0386039c811814b1f6e05640ad90491fca032c10e82ad808a21aa10ec0910a3e070c073902302963edc0ad8fe501ba33da0a5c0910a3e039c81181c302aa031482481571fca) (q (ReplayFast.packedGroup 6 0xfe01f902301ce42ac9fe91bb0ee63c340b3c09524fe041696a8fb6807f013c00390a501ce42ac08290ad09e6067c0b38f0d007e42a42448106807f02546db8ceb1e1a0c7c28f8073092a2bd407e82a7000615a401f80451f6e417402d927f01621db443287cd0922467c0fc90b082cf039c07f8128820b03fc0738095035e4d8468490a70a3e04a400390a5000615a42c390a911ee3c3200ec0331b49001e7868007235642a2003c0071f6e00741d6800301a2112c22790a700d2126c8e2810521621a0c68590ae820b129c0398677215e1a3484b82c3015a074498240d181ce42ac204927f0eea20ec3b987bb0ede4a040588095000615a425b84890916121c85690b1214e4d8403484232046425c90e80772091001e07390ab012a01cca618c71249a11a422590a9214e121c78680bd0812059c41b8835241610cc91b805720ba001c6738287086e26c433b8992803b0eb407390ab012a000c2b4807301a2036406d90072046013c02e8197003a3edc638924d215202d415681050f4220ec7868167812a4934854807318e2039c85580030ad202f42048166816b11a4853848707f2105c78690af017a059c419881d054e0b24293401d81b2401c06d9023032e0174027801d075a039c85580731c26385c0bb83f9082e104c78690af215202c493f80b50eda0564929904927fa42b40d484a10c0202b485882a71add05de06c900701b6408c0cb80df01ba034407390ab1c26385c156810523761dcc786927f081210340a5d0a9215e12548db40e78006052c0bb80e7214a011c1d68b9d1c6e151c32f848081cf039c03980031e1a052c7db802d0162016c02685691c26385c10e90a90b2215fc24a9049215a065413990a7091a0e9c22883112046019418b8985064620840a7920b0f020b4c3c6432386de429c04a84350a3e34240d690a306e22f9484b4317816200b4188902300ca11440ca804d00e6384c70b87b90f6e1ed4905928124c20b4e9b19105054e0b4c85780ad0ed6425a188c159157909ce0bb8794843b05dc7868107090e09ca073c14b1f6e3c34135821d2152039c1fc8415135e114c85240e784e60874854826b00060254786814b1f6e00b42b4848710ae041c1fc840b214a42bc073905a843b09ac0398003012a3c340a58fb7005a15a470985910b1615fc2c7849508324124856879f032a36f471e815920461e5468b80db076e05420a5c073000602547868e131c2e530c63886630296417410e90a926960a4c1219096843b129c0018073012a31c42a394c3043a0e6414bc5170f2908760a58095007e0eb420a905b23e2039ca2e414b800601cc04a8c710a8e530c3318f0d1c26385c6738287052e087414c909721264d2c8568593261e42a40a59048843b15ec2c0829882ef145c0014107812a000c2b482f926f61e2c4634095800615a40aa80951f6e05dc0b690492046063c08390a5043a42a406081bf05af0e843dc426f8a3e470a10ec107214a02547db8177209205b4811818f02fa000c0aa856900e6384c70b8f0d006602e40df87b92416015c1fc84032156125426584732695041e8d58f0d012a3edc0bb904902da408c0c780030ad2055485480c1037e1ef441d87b9241605f42a480731c2e041c91b905d172e50740b382ef1362105c5d04167889611a440b84b6820f0eb404a8fb702ee41240b69023031e000c2b48155215203040df87bb02fa00fc03183f902ce102c20490af2156160471b8d0501ce52741888028812b000c2a481550ad201ac04a90a51e1a041c824821d215209bc1fc81670e6a0eb49188e3684df02c493f82d70ee642b43dd8894843b02548d590a4839b424c8a3909682cf15242d093971db9041e04a90a502aa000c0b381cd03ba408c1938197020e161c2c890ad21564ff43cc923d2442147c291917f214d041e78680b1009a016c85480b5215e08740838487214e105c3ca421da1523c3405887770eda489c93f8223214d041e0cb9253012e207440f9201054e0d4c18f8363214502d60cb802d08160abc93f844b089e1db485380972442147c24f81c2812b02540588f0c812b000c04a90ab016a401c01c81550ad201cc7868d89215216448248f730f721edc905928126c601c4857844b020712543f840b584de025604a9007016a3c3481180030ad2100c93f87730f7648740869048816b0d6c04ac4fb012a13cc8568003007205542b480b500e21df43dd8f7303ae412205ac0ff08a642a42c38128812b00e40aa80950efa01c42258451214e471428f80b52046065c2c140b582aa3eb40b390ad209239e4786409582aa000c2b491bb0f76486c7b9902302ce4122001c10307f2000c04a90a5020e02d40aa821d089611947db80391e1a0abe93f80b11b090876001821d020d09c618b8ae2816b041c0018073016a119463840b59e1a040c7db8003020e124c05a810307f2000c083849300e6133422589af04d6228a05ac3f91f6e49fc3b7928100e64174266844b135e02d41358271212e47f46b84107855e041c137c1112155041e04a90a51e1a00cc08183f90666041c7db826f1b4a0c340bb904884df041c7db8073055e3c3404a90a5214e0e9c3b6877310221eec13781b3034a06ac856904920463ebc6c88155089631c2137c1071f6e0abc1378003012a12540838fb71e1a42940aa81772092) (ReplayFast.packedGroup 6 0x6e403984951a2e00840568121021b000485381ab2186065a046d1bb0ee6499c3dc808d054e000c7f291ab214a00ec003819500e6015c1fc8495099e15a40e2836f05aa365484b4107805e369490693a481ff000c0dc8124806b1144697401d809a100c05c92030039001e01a81b9000d03d606a9022806b00d485640dd80063f940ae80dc81cf02e478640d18866034206cc0951e1903467c2936c81170da4039868d0d06425c25290b0806b06e401a403f8c2e4c3201ac073006a0344250803e80ef52dc2ae403f800604840d98564806b12842bf87968003000c7f2803500ee41240008fb702ba50e406e400180ee412406c90ad032a00fc23290a901b2022c0aa803f08ca42a403b904901b242b42b784890182112c1118001096d036603b904900063f943ca93c507f2408c786826f1bc1022e03b9049018242b4045856f037d00060008f0c807f00fc03b904900063f9411191c51f5a147c81180b79bc23c3201fc077209202dc85490ad091215bc78690a9007e039c852408b807e0b5c8524077806a01cc0458fb700ee124c232814a80ef00fc852803500d201cc8548f0d009a02f49bd876d012e024424d83b50f2a10748578115200e01dc056889115ea06340d390ad20464a0c851848914a60d4c337407780d200d4854849b0f2a107408a9007007e4294786937b2416029c8548f0d017a013403980d92146067407a80771ae24fac84940f5a15e17f485440d9a15e42a416781c28123000c7f280d30121022e1118003007e3f94045902302b63c34852803b055e112c0b3408b811602dea1c8034811700d408a9007027242b40cf804f00b601cc85480dd016e0554244849b0f2a2bd41fc841d054e480c186403f82ee00d601a80d9215900d601a8fb70116119423490a9214a00fc1f0408b8116006c560408ba2be429424e80031fca03d481180d5006a3edc85580730106055467d878f012e34d428f813501161e4478640f581b24f1485640d9884e03d48548f0d017a036207ac0351f6e119424983b5088900d685580031fca01cc035803501ea4124059815d0332037485680ff204614cc0d7917f13aa42942738107200e484c2b48674820f14cc7a7810d24120d046e494cc81ff03d482480031fca057406e90ab01aa063c083879319f603fc85287b722fe48f4a3e40f5884e03d48568f0d02564f14811412b876a000c7f2815b044604aa0cdc79d2159066621380f59e1a02c406cd0ab214e000c7f28f0d005e03d485484090ad6122402b87751076036425b41059e1a42ac854840900063f9401780570eda494c5999007032e04141d4419780063f940d281ab09ee412207ad0ab1e1a01cc24980f5099a124c0018fe5005e01cc7098e1708961194230845f08c63edc852840300ae0abc3b6815502ba056c3fe92532092408c5998af52776401c153836f06fa3714851831f03420d6207acf0d00e603d420991e481eb15a485580031fca00bc852840309ce015c3b988510a260ed4a38861d215d03760018fe501ea034c80380d501b903d60018fe5006a03d41118f0d01b20aba07ac0f5215642a40018fe5006a429c2278f0d08120aba07ac197215202dc0018fe5006a3c340cc90a7089e489c157877b07f2102c3c983ad272e42bc07a90ad01a234141f983ef0a3a4174435862304123a7c65e8c6f18820f720ccc177032f42a48528d891e1904ae03480031fca00d493f82af08964714221851f0256408a0bbc4150f2904ae0018fe502b603543b6876f012e4a04095813482cf000c7f2902302b63c340588073214a36246d490a92156124c0a5c591099904ae0018fe502b601cc0cd8199215a428c24e8ea924b20732086d40926b2482207fc0031fca055c85580ff1e19041e0018fe501aa063c3d3826f026903fe0018fe5031e343c85480b91f5e36a42dd90ac81a303441d690a901fe0fbc0548107020a42ba083c0d11a0a42a41d680ff0f2a429c08394f1216247c41f784a1015601cc7098e170d0e425c086812b07ba0c643118c608257151c2f58480821b0eb402191c707be151c1c782ec820f112c22783df00863eda07fd0a91e1a02f40018fe5005e0fe420b841500ae42bc3b6877324a61eec07f810586d201cc3468683212e0a7c85840ffa15615a40018fe501fe42b42cc8b33034a401a07fc0031fca06cc0d481af200e412481181571ee5039e9bd80950eea429c41d88c701b3112ca1e40d1807e42942b490a91e1a025414b90a6812b4dec3c58d5a807f429485485691e1a4dec1548775084a20ec6ad90a7076a126c8b685f32162122ca2c88c6800f04ac001c095000e429401f900701b2000c85482f91e1a03440824003800600fc80380d9000e429407390ab1e1a100c0b34003892a000c1f78095119d000e0398095000612fc6388fb70ee61eec01f90070ad20434824921d01bb465c811403f81ce42ac04a80030ad201cc7098e17007e009406e80df01b6408c07f81072152052c186876d0ee6494c3dd921b27fa0ab485684bf0b0e31c4824921d1f6d052e24a841b236d041e786803f000e42947098e17020e122c30090b081ff037c06e8025000e429407390ab1c26385c1fc83fb0802052a01fc007214a039c855803f08063c3201fc0ff007e039c094403f800e429404a8003007e42b42c390a905f23c3406893111f6d))) (q (ReplayFast.packedGroup 6 0x481c1318c1e83f31c8c51b8d5c83a3193c0e6c6d51e2d03663118f0f1f4603648f741c58db6209c34891d5077e250418441c38db63e4410293f683070b7c0c141bf8c9641120dac31b191d03de41f880701ed06ae3a5929c83531b6c4e441a78cc20a8a0d2cf7f0d4a4eb20d1c6551cd5067e7f8870f1ff1066e10482df049a4f043e441998fc6522a0cbc6530d41063e7879170826f188c09b41838e523ac440784a706f206e48b941798a8e3e4a0bbc2c523ea0a720b9c01f002a237c10a416785e2003a0aec0f10d2105461e18c10829f2fc42eb414d8a2e381a0a5d4811821052614680091f1d04e62d885da826b099c5568205165d04be51f8dec82570bc49f1407b84b601ea092c1b51ee9043636f94d8820f0cf412d835f0671041632f87230dbe03a400991cf001d03fe113800081ef135c17d40f58a960d1c03f81fb2261039e3b88b9081c3151ca0e40dd910e2a1a06cc66101ab4cec8b880490449034632b890c81831874a4040b78ca608249cc86a922a902d633482df0bb9025e20b91f08087010c5ce408d8116184c046862b14ba0b9c18e821720d23c9411c80918bf60002046ca5d011a0b9c18e90dc811b1874045c2e714c2085c51f831d20d1020e30b8a268103192c32b8aa280e7003c530403f9a5238141218e6c80773f847f582431dc500d63a187351b822c22017c62f16d9001e9958f14800702741618a128003000401790ac800300fc8528035082642a400090a70006113c7db80430896001c824922920463c3405e803b0a460412017c007209200fc8528035082642a420b8073215d000e786803507f2000c7f2802f007e429420990a9017a015c3ba883b0002429c2438417215e00ec8558007209212dc2b590ad00e706a4045403f807642ac01a83f900063f94786802f000e412400090a71c26385c27382612152125420d90af048e417401f876f24fe0c347db89b102f20e5c177818323c100fe0018fe5007642ac2738f0d0002429c1d38035005e0fe413090a9083642bc123905d000e4124039881524220f3422584511f6e51440aa816901ea33ea01dc03507f23c3400090a70832107420a90a9215e429405e844d074e00fa01ac0072092020c85480350076066a01ac0832152020401a90a51e1a001c82480730806095c855403b810642a404083ef0036000c7f28f0d000e41240398e131c2e0234569927f01763edc84b803b072e2344a3f408d8002429c246808d01020fbc0128035214a0e9c00390490eda204421a8d910a3e408c0d1814d03ae2672046c083215201cc09240838002429c01a90a51e1a0ffc9bd80950eda1dbc2b4881101a24db49f390ac810300d48528f0d0002429c24a84a1215242b41ff937b012a30443b6854f1a9d00d6786800720920eb48d583ef29e242a40558485094242c48568081215610242b580350d0e0754970909681030eb41f794f123e2001c8248091022a128485691ab215242c424285df200e020c040866681073c3405e90b10002429c030909312a60ad47da886722b9020625090ad200e067c78680bd216202a4055804d000e412400090a700c202043b6920b012e51a485183851be20d8c21d9022810312848569007033e3c3405e80031fca00bc026800720922b4c04090a3057612bc74f808f04d613d47db4081815635da01ac0072092000485380031fca00bc05e809500ae42943ba883b096e112c227922d1f6d0086198842c800f1bfc0038021215215bc0608001214e12340ca806100063f94046812f24e64c8467e87b524ce49f40aa8157038a408c01080dd1f6e020c8528073281e010c04090a90002001c2a680031fca384470a83ad016a401c5998035215642c46ee86870cfe02a484b917d1b664d041498a88816b01cc01080dd1f6e020c8528043010209ac03180e1281237140148149063e0cc40f29303212502360469097016a42c401ac083214a00d4a5e40b5854e008406e8fb70106429402180731c26385c15d82b52146424c92e828308ee11d41bd82ea811b008485486872162020c852802121521a342de4035800e0084854856f0002429c01a80d9214900d61fc802101ba3edc00390a90ade065400090a700c2000c7f280731e1a013408380b50069020e00090a7000e0084854856f01b100d60aa8dd6804303fc20c8021235642940038001214e000c7f280351f6e02cc22893150eee1bfc1954035806a03fc00080731c26385c68b83b70036009424a803b248a11c49a7873902e6054471e8080807711cc3cf8eae806b00d400090a7235642941d3800700063f9481185231f621eac0a78d91078602da01ac0031fca46ac852803b000e00048538035204603540ab8523011a03da01ac0e7075e00d480380ff0b1615a40108001214e001c24681950a9a0184786804d20060554a04853709be345a01ac0ff075e162c2c7856900063f948d590a50076000485380731c26034c909803502aa3edc68b802500360edc0a880831f26020207fd0ab2356429400090a700063f94003810d2046465c07f4125892a1d4a086c0d502ae148c67d808da67e3ec2010cf0d054e001c046802107f2000c7f280730832125420d90ab215e2ccc1b49007021a02b2010d1ab214a384c70b8021080a42bc24a83f50be617dc8588e9905760ad48518d99212500861538003000e) (q (ReplayFast.packedGroup 6 0xa0c9348c9f205a410434290310e1640fa129ced31b1630a20fdc98b00ba018402d89a9133e392470f87dc82f701fc02e806100be26cc4c5817b1352271c32a869882f7262c0a2816f938e018402d8e4910522224947865500ba017c323832912b900de01b8021068e07ea0b5d411284a1fba010c06100b6017c39287231b3a00846a382931aa500866ce8b1d0e461c9403f9371004209a400880ab1a6900de3a4806100b6017c01b8d9d259e351c71f92cd0f8e4f4c76e403782a209e41b380370a5214542a4874912620f840b5859b02f605bc0d79195024505ee2a487490a2a166c1a0852902f605f475780172366048a0bdc9c100ba016c02f8f9d1bce1e6c1298f9b1f52178c20d8fa682d712f402c89310e921b7402e805b00be05ec0b58e3b1f3a0af47cf891705ba25b21f0c9310a921d2436e917302f605ac8b68de686cf13b401bc9370a3207ec3a4805b00be0d0448b8037129e25341b386ef026e1c444ab8609078e2d5201bce9b0a9a1d2402d805f20de1fd43fb884b08921f6c1f0896512d225844b18037026e27021f0c05b00be0f7a12bc05b00be095c32b916687bf41bc3fb844904ad05460a889cb055b14640d54293a84a0ab210acf2b1b3907ee13c893082a30174030805b052626cc0a889a3132237dc42c885f23aa21043d989331292058c47894e9122607ec0768fdd133507ee14989b302a20754030805d134626446fb885b105e016c8c28e49130d05464d481ab04f2146c18d84fb0e961b7402e806100b60f7c42f87b30ff60f8483783e30aba07ec4c691dd02c605447e088e483f726542a784dd06361d2c0d5851b07be217c3fd906f07c61ecc42c884b108213ec02e806100b647740b183bf03f647a44e041fb8dba4cec1f488e103f608544b743e9a91e2a4c474918312fd0f861ef885910962104493891f124613742a7948f006e0f8449643e387be21644258841129e25444a684d70a9e523c01b895707c3323c4e043df80ba01846fb915713190a4e02e805b13961b743a581ab07be0f84593851b132e25c463d8279052622ac2a188e712f6058c8ef8a9287c30f7c3a586dd07c209e445588f287c309e41498543126e26540d584fb00ba016c07881630f5e21042788fdd0a3605460a8897687bf25743a586dd132a09e4455893700ba016c02f906f0fee1fe441787b102c6239c70189fb0cae238c62088d487b701fc594926a879f4ccc15243cd8052545c98c43af8472420a1d5cc2f18ba03a4a6943a99ae635d43a343a1a35e32ba0d5c31b03550e6e7b290bd047a43ca1ccc2f1066d0e5e119837d81563f321b8c2c5271e0a721afc7951a2e11ea1a9c09d26710d3e2e8862c866747c45d7424d854a196414d41ab83562b340d5824d0e96464430483330c522cbc2d2834f067a0d0c5678a410e420f8a1a7c24d044e1d2c347835e866706ac1268b1515de0d3c1998b26835709340d5874b23221a3c1cb837d06660d4c1cc835306660dc464e84ff18f50dc61a98397049a1a3c281850906e10e666088c1b09fa301a1a9c39706a609321cbc74b23222de41cd862916a60e643a591910c521a3c1cb439b971e09340d58fc4873313fc5b64397a492039c890438f86860e6c13f93e286670ccc0f08e0686fb18a41798227159600041ad83430c1a3cdc55442bb87e60fd4013822e849b1d2c8c8868f049a0aec3148ca9199a308c28184b5250a445215dc68f172209341be81ab0e964644304868f05760824a0f87e710fa4c74665837d05761d2c8c88609041206aca0f87e710fa4c743f488450d1e0e3c7ee8c84871f1a3c65342bb86fa09340d5868f27ae31f2126c37d03561a3c3a591910e2a1b741c786490caa195c3298397049a31445ac8c3914fa18a41a18bf71daa13fc15d8c3e872f30ac1f48a8a871f0df40d5874b23221a3c1c78629072732a45c88c851846135427f9404871f0df40d5874b232218243478ca9190a336426a824d18b608241c7424d83c2151c126406d85b601b21c7c3c907b627921bec68f16610cce0f0874b0b361d145d441ab86661a3c59883330d1e06ac1bdca2d01e232121b8c74b15fa089c5658001150a0d0c1ad436386b603fa1afc00106b7466c9c7839a86a71a3c113800127164e3c80d434f8b8e2cd2199c0ed0666089c3478643004608c40004333959a4cdc0d5c345035607549e44327958e03c44f84323946e2c6a060c0c109760c8c30d81ff1116187436a8873116a1bdc0e68ad48183140430c832311160302191cb670646192c38e80c0864718741918c670e3a192c7bd8b60864751e42868c112906003a18bd3271e790c461138b56861b0f249c842fb868e1d04a4b42f98bf64e2a17bc6ef19210bae16f8a3285af1b5416ac71d14a902d6325861101690b4e07882cf84120c242e282f70fd1036606c91708593036414b42298e6a319411442bba0022462131c6b904c50abe01682ae82574bbc09542ad8e460e4a154c05112350a7ea63888c852f16bc77742938e4a5182139c347149509be1da849b243e232a0a4c6b51e561cb4398872f0e562c74555828f181606b439192fd043605246674267859e1c9a131c6c70d810986327845684af195c71c41018dda0402126c7490a32381c2cd4223863614643e1421d8c4624fa0d5c31b0355085622584c70962445a0fdc3410e4a) (ReplayFast.packedGroup 6 0x18445d1847b08ee19840a8447b8cbe054223bca6d169e2ba4a7487e70892052c0d58bf700da280428c801288eb11c40a5860914b511c6238865f0e861cd439687411f1e052c0d58649180a2bbc5398bfd0db60b6c5328519183511c660f8aef15d62d4a234cc2515de2e942928a7288cb53fc593414b984e301430e846902963dec5c9414b984e11949c4814b183e2fe4237c3df001d119661384650297187460294fd029511962328c1f184e11a460b8b510c3a30147bd8bf901d2280c22f8c0288d31874602864b029511969c48c2688c703c40d243d18b520f42230d4e3143d117e30e850b28a61a8a010c50d0041115e5918872889b057c40083bc888f19542bb4443a2924544291904281030204285934c8883057c325820513ad10f6147861a88774e3430d4437868a24a490b443382be4c4c72f414785e2051c19b43d18dd20f42216c39316610cfe19f918b03c62bd465844238f823eaa200c80b29d10e4e1bd839287d31b3c54e43e38c461bbc4e64269a5d223741344161a3521abc72c400782c2001a1f0c5d329b50f7e2a3800902190f165208505159d0dc60ee8345239e061458e8aaa839b073434e86a9250d0db636f836c8043143c63d401d804200721b3c02120050cc601085728653008467e4315804251a2186c02106290b2e010875e856f00843ff429380422072145c0210eb10a265cf8bbe84f30b6c16f8a6284eb2c9c6908bbe84d34eb410493ce84af4e2c1b8417b85e60b7468a94af02f5095616582bf0275094e31581990c5908661989058842b2b741e288cc840718a41ea8c690d7e1c5a036c20500d907ee16d923e83a3323c39a9170834f0f74884419784120c320bdc5f922a505be05a8b3481df2c7c0cb8cc116fe0bcc36d817b182a31cc0b78cb901de14a48dc8cbb1926311426a8655125632fa077cc73163e2dfc65a8c9309fa51bc07780f3034e008426a8b7f0dda05ec0b78b1f05e61b6c4d387e10fd2475442292eb275632fc3ae88270b5616b43278202834f2dfc3768197198205ec60a81a702de32e43148b1f05e6518ca7481ff153e176483183bf2756168c35841a7832e33040bd851b1829066628d81aa832f2c7c0cb8b7f18e606649894197832e081454f41978c3a16d465c8c73032e03a450c845d0333140464941978b6a32e418c81ff188a4eac0e88cbe82f72dfc0d38cb9032e3304310817b0df6066445a41a7832e3304310817b0df622d43f18b7f034e07fca318b1e834f2dfc0cb8cc10c4205ec37d88b50fc60c6458f94e9153e31cc074845d1431065e6398c93034e187c0fd831b0ece2c7c0cb8cb883f72f840fd8c7305be146465a861f0db23b6c65f41fb834e07ec3a48137042907ee0d58be1034e187c16f817b163e07ec87d8623042b05bc65c41fb834e32d425a861f035605ec1fc94231d76452c9d686231971069e65d81a7196a14640d58b7f17c202d465f41a7992632ec2e38cbe8333066458f417b98e613fc649416f963e4eb40b1c6a50d52082449a416182c208f412490c482c331fc87d41518c2e307a082c10506861d2c4a5835b000219cc3d181510c3e4de20a8c2411e8904164a386c30356252c3a58343020a04548cb83a3073a4e3c0d889ef26ee29a2082c3430e9604141d1894b0f46458c12a937914721a7a082c0212026013c8b187a30356252c3a58343039e046c7f98f4301a60d6c00089b1070a440c4ad82b71b72067472d9267090a49cc05e8a3922310186144821880bf330c1138b8080bb0d0c0d3405b8fd60824184405980fe35aa01bc6d90e51008601b802112f200dc37386e51285008602c88b5020a00dc30989b700be22d40828b35116a008401b86d500b6018408685411c1221ca02dc7ad00ba016c32a815080c322d441587ad00ba018402d89ad1c9205460a888ed02c626520a8c0e91305041638e864b204e00da02fc05d006e184c45a88070fe61eb4030805b00be243c47c8151063223d4481906f02c637dc47e88d5020a24220a8c8b50fc607fca3188f480bf195c45a87d91c810086010821480b3003c01bc05902a2247449e80371202016c45f405980b200dc48b405980b2081449b4059926e1b6c16e805b00be09d43548256806f016401b805d00c2016c4d488f3132a37dc42f87b302dd016649b815112da07ec02c89b302c21ebc4ca884101e23f744cf405982f6257419f89cb006e085402c41fb806e23ca0bdc0370e4205ec46c86db20de1fec39480370c9623b20bdc05d00b6265412987f90f6205be0b1893680b3150413c941c806f272c0a8803700b2004c02c805b00be25b448b895d07be24da0b5c6ef27b10166030805900b605ec0b781fb04d23f2a02cc05900b605ec02f81fb1f7e05bc134405980b205bc0b581fb02de05ec02e805b1f4a09a64cf89b30a9e26a20fdc16f0ab901660bd816f03f6470c074805900c2016c02f88fb1f7a379c1df825b027a40444e38973137e192c74a85a70c2a3ada0fdc1fb02df05ec1a3805900ba016c02f854502de05147488de7030e3e7412e825b04d223bc0e980fb088246c2134c545068e05140c3843d03a505be0b780e900c2017c4df93c7138d05be4d9816f1315094e837893682f701fc0bd81fb83f626ca0bdc17b00fe15144d9825300fe09a4258898a84d30d1c36e805d00c2017c81d90290516))))) (q (q (q (ReplayFast.packedGroup 6 0x34a4736801f011e0d2a00fc063003e005420d84191d9a130493880ed1a5239b405d849500ce1e4403b8d9b024613cc0418ed080ef044c8cb80771bbd019e06980671b35033e0f582c5015f502c10b408b811639b2047d2b9011708f471540838b0e0d32033c6df271a044c00a873f0e661b7418e9421073d018e36f8495007b22341f7401f8dbe1b74688801f248e3a3200fc0150492393200ac03d002a007c36f86dd26ea34a200ac01f00c6033c24a84cb003e018c9ca8495250a033c00a86b70d66019c17491fd0005019e36f801f00c6345c44693950dba1e5406c91ab0116020c28e93751c0a1cf439d8481011e391c0f385911bbe02e42bf8ed1032a3acc2468067074a006c0128495009a1cfc39988fb01fa0d2c7238e8d022e366c069828b059635e415386791dad018e00f87950e7a1cec0578063090102be01e801f0f2a036436f86dd07ba2ebc28e856926ea3acc76180951d49022e20684031d49020e75184051d99019e01980311be5018e5d98478807b4e5400fc03d002b0054033801f00c6424494a403d807a020c09594368107020c057803d0dbe094a041c083007a02bc045873d0dbe1cfc39986dd0e7603d406d80dd018e0b8c5d484210906196c09740dd8116020c095873f015e1ccc1ce803d01ba0fb46c640dd883a04a206dc03d01371b7c36e9246810700f4057873d0dbe1b7404192472989020e057837f007a022c36f86bb0e7e1b7406e809b0152106c20b85f3083a036c04182710366194c3f2861317564f8c0a38c43038e11c470040db9a463a8c75c8e97009a02f49bd920b01b503760ab80af007a10741f68e5b01b906ce96c8eca82af1b741388083015e0fb472d846928f22a3c67480d116d504ae057808b007a1cf436f86b70d661aec36e809d014e02ac15e82bf05860b84129812b140e491c591876501ba159404182711baa05363f28bbe81eb1cf43998517029a166a057c0af057e1b7436f873f0e7602340a9835681b7376475c8ecf03260c52057c03d01b6365404583f905ce09ac1768153015e077c40980f5038e3c2c36f938d0dba06cc0ab831d1d1106ce36e831d1d01055e36e81571bb615bc2108d391586373a0abc489164e31ec0ab8d39135e115423d4157809a06540ab8367118635041588d4482af055407893811ad235b478182a90ed903d606d82e705da077c409815304d6365404583f901ea36fc6818e011bf234f42b789af11862c9c63d845308aa057207ac0db05da077c36e803d0dbe18ac65e86b70d66020c7838679140d036e16186b30d6e4c14045803d0dbe1b743158a07063a4e0a045c08b25c20b0435d873f0dba0c7473b927b066a032e0078af681170e4468881d5070a0e441fc873d0dbe1aec39f87330e76022c6f68bb5042e4e341c793811a9a09ac85a83a91186056c6d6408b83c20e4401e8083083a3a12041c6df0dba09c4596820925b2328a03bc1571b7500f61fc873d0e7e1ccc39d86b9007a030430e8e8d1d9a047c28b8419082a047408b8ddf1a523b0c752834b1b3600cc9bd81910ee61eec77e836f037a26140ab8ec91b7612849e28076807b022c1b7873d0dbe1adc35986bb0e7e1ccc36e873b185e032c06d82e101ea02b41578083031a073ca6294830a2e166c96381b31886048c30380ed25720d5c6558155007a45bc9508a96807b0fe46ef92711a52381401e81bc81eb1b7c36e83ed06c5020e04580cb01b60b8415783e70dbe1b745e1916f055e036c17080ad185e1adc35986bb0e7e19e4572860723e60b147198a9705ea1f94950898901da31d404186d30dba2b9436f8c2f22de1ca43fd8bc30e7e03d453b848519be2bcca4943e78d6e1acc33c86071dae1b7467a86df185e1b4c1628e47104e21ec672863b166e4ba466f42af8dbe1b741b140db8dbe1adc35986dd23fa3a7c17483e70006335a065c3f90dbe1b7404d809f0196033c06382e308d228fc1f38df91a0636fc69e8cd707d6036ca1e8485089e37d206dcd3d24fe1dbc940873b089639f4157931502aa05646b38da301b6416a045c3f90dbe1b7439d8cbd08ea033c06381df08a250f41da844b1cfa0efc6ee808b08ee09ac69489af1abd11de36e86df011630bc8b78bc304d6057449086171d95114639e86df0dba1cec23f8c990e7a1cec23f86dd0dbe022c135847722de2f0c24284871a3a3aac6aa845102ba230a1e4c3c909c9121e36f86dd0962185c66344858dbe1b74a24447b918626bc229815c88ef34a47618eb3257e357a23accbd260a1b7c35b86b30dba02b4001836399ae0d8a238c6df0dba39ea234c6df251a396c10b412f8dbe1b7410b812e8797184c1e543e78dbe1b747b043638dba19cc7c68ed6838f1b7c6cf41518cd233720a5cc5319a9037636f8217038d036606e8c2302a2052c06c8c1f227e2bba13bc809279505ee2ef836281bb2bbc612864b16a6301406e83e682a32bbc0a8817b227e307c3a187350e5a1d047c78b3f14b21924602890c82f71d043a1872d227e307c39a8f8f14e608145a987410e861cb489f8c1f0e6a3e3c53982dd0cbe2ff461286db180a09dc32e9463174a28148ea817b296a06d60a280ee82a305443308471183d05460a88735029611a42388c1f16a229bc56581b5184111c689f8469966a05460a8831f15de11a43308c1f0c2e2b420a8c47108ea) (q (ReplayFast.packedGroup 6 0x419c5908b3c838306fc2a081170e46003c086831903fe1b549d48a41159a2cd448392af13c222d40a087d9078906fe08b831903fe4eac0df86550382411456641c18caa25f20dfcb5f037e317a0a2ce7101b104a63348bb0822f045c0078613079601646648613165e003c1a2861d171e04a495781450cc601fc6408e431949051630988fe828315140a283411ac633e209ec081086501f6331847f00fa11e203dc13d028201fc1a38663131e0f3c03d41a385b203ba0bcc53701dd052630f80d8824f0f0c06c40f580b20d14392872d0e561c8c077812701ea519c14e81d5073e4a946f88cef1a6a22a207ac1270e4603bc1a281d5029201fc0bc80f504ca1e24291875a82f30d1409381d5029201fc02c920525961c8c07a81210f120c6c21e8b1282931cbc396872525ce2c740c341278e5e0d140ea81490e56075439787230e4a01641a2815506de0e7c95291f5086e33bc03f82871a6a1d5c09388a70ef21e241899289257a01449308b3882930a3c0a4818681eb1c8c349838280c314540d54059844601840f8805902f203d4105417983e2018402c83dd0e9a088c0ee85490ad209ac0aa836f26ea18c482b8ea70382068c3db928102f23f24059806f005a3d620bccea702f20a547ac9085048643b20f8c0610a92043451b89ec80c307742a485171d7a07c411180610c3a185c66f40618a2e3af42a481dd00c207c6268810c80c30d5c28b8ebd0a925314a4184bd098a07741118925068a0d9c1b186130876186c44694dd158200a40f881ef03d6018458d87630d7a099c0a892470c0e3362030c3450a920774a6e89250e9a068c0bc8061294e4bcc29881470dc203045e29067165d0d9e0ff861b19be082457c4363955e337a1abc1550ad20dbc2a494c503ba0fe43a684130f06106c13590571eb2230c7ea8fc9006205e4842435589fe03621a5d26501dd0c9e36d88c4863b123c1878394862b44348838523205d0c3677885231ea101de38e8076802b00541b842f5802a22da174c0151f0109be00a826e85c7005463142e1802a387216cc01511550b2e00a83b2858700548da42b1802a26e2157c0151fa50aa600a91ce85330054903428b802a49d213ac015230509c600a8f9284b3005474c4253802a350a103c0150c09003600a800c840300548d041f7802a469a0f0c0151275077e00a9178839f005480c41cb802a16120e3c015122106f600a8a80836700547e041a3802a3c620cdc01503ed065600a83b882f3005414c4167802a18020abc0150e8d051e00a86d08267120424a9508825f315413a402181ea0c6409780e90c3a0364099801300423234a6893b08267005400783190cbe473c0ee86c70d7a1b143648f9708da19149cb8fba825f03d418c865f0c3a1bcc06c9429077e04bc099871d0aad04ce5b680f501b21bcc18c865f28520efc9fa812f966a322430e94c90dee22cc3f688bb103622d441f87e3001e0c64286845d13ea53a417989d707be287c97584e909e212d455d84db09b203cc208820104720c32095c54301dd03de22d80d881eb003c07b80f50de64dd43098129971e04d459040f781ee04a407a861325d903de09480f50c2603645c78cc90a1e458445a87e3025607546409185293e03dc07680ef25b605145e2412b81b233248b088bd10e222d441f87e30c42143c373861b18ae07fc2569067283e06e45e280ed24ca320446980ee80b300542a481dd0e9a0d0c331806700b245e403f949f1daa3e8458e821b25cd04a608b861d0e9a03d430980d9171e1b9c37b88b50fc604a462b806727fe0162094c613171e1b9c30e86f7116a20fc66e864b0a920774492874d068612bc09982d104b20d241eb8bc5025203bc0a281d910fe059a094c8d31901045e07a86130c3a2e3c17986e7162e4cba07ac613165d03760d180d881b7194c069c61700c60b7c72540cf8c1e0362057c6170335026e1a081cb273d023e25780d881172c9406c4083878e036203bc64b02c1019e00a817880c708249e0403f840e0b62019c3fb01b1007e1938b64802b019c01f801f002a022c124823d1c4238ac2f986871c610056041873b002a1cfc36f803f00ee085ca0581e50032019c00f86dd1cba343471a8e0b1c9a2b840318e6d0c622c3c01983f905621b7c10b826b271a177c00a86dd0be639cc24580570eda1f343df82a926063eac0c683550216394c18e8d8f070206446e34083803e005436f8083042e07b4992826b1ba201240478e5d1a1a352404d8e56811f020c0f68dd100921b7c10b826b264a00fc00f808f047a38846a08e1b0137114c1ff89ae811f007c033803f0117347468380630d0e34a42f98d2c810700fc03bc083011601dc681408b84863892041c0151a1a020c6f44067807e005436f86dd0c56335c0458d28807f005436f86dd007e18ac66b82351a5239b403380150dbe1cfc39d81eb015d00fe047803f003e17ec3018ec30d0e3b5a047c03f002a17ec736403f802a00fc00f8e5d0d06180c739403f8492007c3468d1c803f023c00f803f002a09241238de8811f00fc00a8d0d003e091468140838472382a03bc23d1bc500fe00f809b002a00fa033c2431c09007e00a86df0e7e1cec067801e80c70054033401f803e00540318067848208fc6864063802a382c1248d06803f018c00a873d0dbe1cfc399873b0836) (ReplayFast.packedGroup 6 0x2b61a0846b067101d604d8c0f06821c940da807b021a3e3c3a783c7079616246be818700ea02b412d839123820f3436783b507d5026e1a0872500b2072c0da807b021a3e3c920809b093a0fac36783c507860cdc10983cd07120e1c03c824c8137043402c807b036a041c0ec9241068202b41cc82f1069a026c36786cd05fe0bf419c8d7d050e0fac5a685ee83970164074814b0396098c07480590422198449786f08423052c1308277024e082a0e5c0e900b208440e5834103aa0944312822484a30dfc263825102950846108838300b203a40a586610539072e0e58211829603a413b88850281072e39b805901d20d041c181cb042209dc258822284230164074814b0cc2084414ec92f04c70efc130c277085e088c105889704c908461088059029603a426381d516060f84128c20b04ee049c217858d076a44b20e5c38300b2052c074866102a20d043928f1d26e649b41df837f03aa09dc12882d1053a0a941cf8079065a072a128c60904c220c44528696843f1084889410d80f606d41a081dd021a03bc03486cb077619841e68213105a176a0fec341036a1b3c8e08337058e321c00988b9079638ec1ec826283bb06d403d83f0803704b400d41af89aa13ba092c13d04ce14940a540c986e20b5c0658c7880c3038c0a3401ba94a06d200cc13901e207c200acb830295004600882ad03e20ab410580f102710046076874d0a9235ac0ee8345124a01640c2801b0b3a03241d980190e5a4b3c3e391ed0022005c04281fd0582005410f401981da006c02c874d03ba15241a28d6b0b3a032475e82a9006a11cc04292b700320494030870f11062c0c4ac412581da35ac02c806b027a04e445f8140803703b46b5801b0e9a031c94d809f013a07742a48345024a061200dc0ed03ba15241a28185086e35ac0d7843b0a2e04b402c8313055201642088649124a34ec12883210cbe021400d89ec86434dd4318838084a32c1c2a6825106420f2c1c5820a8643052c38e834905e204e41338cff064909460a5832105e204f412882668643052c31d863d160e15341e5826d02720e141c7814086274b3c9e9876306420c4c31e814a887710dc2bf8d588823085c020865f010906be07684370afe35640ee834501da15240c2805903ba1d341a2839f1d3e04b40d7814b027204f43e9826687030e0484741af835e10440da44379ad63eec2a481dd068a06140d78059086e12fc75780171d2510de6b58fbb01921d342a481dd0bce0d140c284cb1f2a11cc90282a8806b0e8c0ab80c7052a00d2219cf7117f63bd2210d1170a4640c220ec00f041204e2207c0cf07562e2a1b1c56d1f5e214c1b143f98446153c132405787f2015a1b1c3f906c5036620780d887ff0ffc06c405380a6036202ac05501b1102e20580d88807100c06c4407880e03621fec3fd01b1101620280d8883312d406c440988120362206c40d01b1105628180d88827142406c44118a3e159a1fdc51f09c503be29c80ee87e314ec07743eb8a7a03ba1f3c53f01dd0f5e21f80ee87a714b407743cb8ab203ba1e3c55b01dd0f1626f80ee87871384077407b8a8a03ba032c06500f50e6619e83988007029c00143b98ca618fa1c8c3410721000e0518002876706b474542af8d920aba1d5c61501b100fe01f8e690f910ea6870902b0a4643921d2cad917d22e645688bec86670ccc06c43a185d20fc21cac2e915fd05165db814487230bfc50b438f85e6273a007c00f19bd0e1600783a08707003c6714381801e28fa1bfc00f17710dc6007940686df003c7c6426d801e09b21b3c00f15c90d8e007851086af003c5ae4319801e288216cc00f170d0b5e0078bf484ef003c6304267801e2f2a132c00f195d088e0078cd28417003c64541f1801e28c20edc00f18b9073600781db29de337a0e0cf090fc609da0dfd2bb10620d1c0968189147a01ac0dc8e490a46111a0a8c00f0755052e0078ce48283003c5ca413d801e2ada09cc00f166d04a632f83d30271045e81a912b0a46449a086c88f01dd03060a8814a81030b7c5a44021858a08c48cd92c0801f045c00780810182043438e861d0042057c5938ac52761008608b808101820434330802103fe187432581cc821b198401081ff0c3a532459a86f7116a1f8c0e68b2106122da42ba80f101d227d2010d37300410206007861d01023234094810d29ae1b8a086c129021a003c08b861d0daa03a40df857d116a0b54515845f199504a60868081191a003c08b861d025203a40df857d116a04f459a94df19a104f63259026825352c409e8129156904f664694b10c3a141a086c081022e18742be88b5191a1b543f18140810352c408b861d01020434074831903fe07042ba8b2102bd043630e800f0afa22d43f181bf0daa0b5459a94df08c10206007861d0afa22d4009861d0daa04344398081088204f2086c7e3021904a60948f1a838318747bc81cd275106fe30e857d116a0b5c6444141863207fc2268872801f003c060d4d10daa030445a87e310e60436354871d156a53d49d440c18c3a130a007c00f08de045a036c2d51911003e08b831903fe18740078b5f16422bea007c1bf0a82045c391800f021a0c640ff861d0382050406092b50dea22d43ec87e328c627dc0368a4c828306fc2a081170e46003c086831903fe18740a080c1256a))) (q (ReplayFast.packedGroup 6 0x3c156800f0e964fcc4f78aed0686312c09d40398106170200bc1d5002d00d60419020802f02340ed81dd098e077400781db068a1d2c1d18017006a3cf40298055009a02341778fc720a20e74160815500b244243ca80391f86444c7ed8d8700e20e9c000911b0eee0ae4247881105260cac21a818d222e12842af4059801e023400b81db00b100d6007808d002e076c01a805987ba174c0828086806b003c1a2874b0746023400b82ef03b60e741608155035600e401a8111071900e6007894b020a2dda01ac00f0f2a1d2c7ed8d87000200d469b8d2508fa223201ac0511f8600d402a83ff209e441c8069111221a123c0c882b90ade0ca201acef91e723b7c7748dff007206445234017801e021c1a2874b074603d41ce8017050600d40ba817f024206c496e833b13dd005e00781db011a021c1a2874b074603d41ce818101da03e400b805d050a50ac0b8805928ea389a02cc00f068a1d2c1d18087050a068c0ed808d00b2131c07a839d058206ac08281cb0e060494367828a80bb003c0ed808d010e01642638273068a1d2c1d1839d06920024151805d25e60f7409681ad1cb617c4251849b05123f0c41e8ba6802f003c1a2874b073a021c0c080f903b603d400b82a300ba4bcc0da832f020a04943164017801e021c0d583450e960e740c080f9002e076c07a82c51b3209745348703056106060c581810242086417d4087801e0ab4009800f068a1d2c04341cb9a6e3afc0e54017801e005c3a58345073a03eca10812083e30824060408d801e1d2c1a2808d074647f4156827513dd068e007874b034500260078199001207c4585812715f507c6007831b03e21d9c1568009098e2c9ca7f81f3a3e244220f8c00f055a2c9c18d800907ba07c4a7f84c7221107c6004821515bd076e0cc800e811b003c3a580f503bd00260078199001e002404681db165e197c8b880851e1d076e004808d03b62cba0eec2ad001d076e164800e8013003c0ed8b0b03e200241ef935d164e04ac58a800f035613ec0ee8b3083e3023459741dd8832153c374884909f1076e0468b2f010a0fca046c00f0332003c1568b271616194c041889b0119075e5b18b34836f05247b34195a716085c5bd81eb12ea24ba086c10d032a06dc0e68405015b02b477941cda25a148c81b41b788160ff41864195832a102c1fe8f56832b3d942029134821b10cc60e83ff021905463568376829701dc6624141801e1bbc3118c8f29b643f209ec2330462029c31b4139801e47cc11681d1134904a662d822716bd049600786ef032a0fec16140f3a7e636c468940ef9e4a100c86940cb811e4f32064c6db083207ea03ac6f9170101ce59393ad1435018600787110dde0cca00cc415101900567cc80608023029c8f1400f82720d9c008800f0db6054439487eb002a31ec18c8f0905b1005636d815106ce0062008c367002a00440a88128803322bc4228019001f01cc0a880c90fca10740748277002a01cc02c807506e203240a887e504161b6c457884503fe23141118265001e13f409392ea819301cc03a826681371da4436833080e700540a88125013601cc1b38011040a0c243f58037041502ce97f820500371b6c39487eb100252a400d408d8826020c0ed4015841600540a8814b0e3a0502025c661039a03bca0983ea8037064c43784491b5645a413e80f3056602cc038835d0ffa1dda00ac0c9009602340a5871d013604e436d801502a2082c13b939d025221540eb80ed0035032609c80cb0db6032409e40cb85ae032c1338139002a06dc0ee837306ad07761a3801506e906de1a381b706ea09da0d7c0f1035d076603d94e4801f126427e92eb001e0efc0ec41db87561aaa0ecc65102960f441c141cd8cc21b2c1e18b0d0761072e10f81bd862a0ffc76c400d86a200340f9822b0851061ea0581eb2a01056e4588120826704cc26340ef87d62b04077401984ca082c00c8fdc82a3192c0a54141827207c407881298df20502086d03f229e148c8a241079f8e40c40ad8ff0818f41c42048efe815b3d742918f64814310648fd401b8682052c00d8184802b152c0ed80ad00f61c7c58388c510aa028400a820a815b152c13b40a3824e041a050c54907f201ea04ec149011e1a5a025c04b0e3e01cc0a88141121a04e204cc2dd1ac1023639a8075039902168f7812880e701d409e4069882a2c62025c1b50e4a01ec02580690132028405180a5181e07741548562809701d41a0804b0d961b3435f81bc8097026c0868725068201ec0ab8075009607741f585890d9e061c19b91c111723d04063929900ea1f3c39282a9011a1c94154807503fa0dbc0398f3520ed012e04d810d0e4a0aa41a0807b02ae01d402580ef0a5616240c38d7d039647040569517013a0f5c04241cb868239948e983d723f25472025c09b021a01ec03a83410d9e0f148e088b92972111412f87d523a638ec00781870096176a086c72505520d0403d80a907960fa4077409b802601d60a5813900ea026c00741078826522204dc71d275901d60a8866101d2052c09c871d0db601d404d822304ee082c193842f12be22241df81270c8224bc1c1409b82961c7403a80e902a209dc09c86db115e217404d812d04da459204dc15100ea052c04d871d02721b6c394880f05ae4b440dc909f23aa152451e94ad0281) (q (ReplayFast.packedGroup 6 0x49420a8c15102c73fd42028ee482a352f43428ffe824b002400781250b5e1bbc7fe82e7197a418c0018ee5048247cc7f34125801e00240928017197a401409dc7070e1a242a092c0091ffa3b942028ff5197a158208dc00901a62f6a083c05d1419041602e89e881ff00245ef40f58ba60b2c8bd821681b3412c9a48efa8187027c8bb90be813f08ec11c8f6680a7194c34b94991139014600780171ece1c3c7b1403d80ba277200bc00f007a01443148627002e41f4029911b03e2003c029911b007a014431394731661026e313823080a7003c004803d00a2189c00b907d22d6435c11b915b0001014688c801720fa091c79e4017801e00f400b862722323cf4124824121ae4b940004017802e465c007803d00a24464314938b111a146c88a80531a7e445a029c001201e13cc3398ca92236089c07340518012005c8cb938b000208fc86b916b260a446c4de85e3185a2e4200bc00f007a119c0289119002e4e2c0008053047e435a029c00f001200f4233851b00a2005c9c580010e2e1b0c88c82e722d609fc982911b06764c1c2f193932201005e007803d00a24464233907d048a08ec00b90d680a3014402983170001014e007803d08ce0e5a028c00f007a18a4946888d271a085c02883cd005207940f681eb21920024135803d20623cf4a5990d7260a0a3c9838fc7220202c401688c90fa2015a028c00f007a146c88a9031009201040228f3d22123f1c0838ff1016236a201ec0090186000402880d9007a02ac04f8f3d0f2a128c889911b05723284880809b29660154029824121ae37bc88c8d6505ca1ddc6828fc71f86179201ec0c3007a05041fa403d807a036204dc09b033a064c807811520a1030e007800901b2026c79e92e521ae030c02681eb0a3208b41629233014e02ac15382cd2202159488d91170922068413c8011056e0b7c340898f26be0d6456d8f892541036618b8001001e03640e880f5271e435a07ad07d04863cf206cd07d1e7a091c18b9119000217ec316409b801e026c3d291151e7a17ec00084032212341418b409ba22a3cf420181f2802302cc20c84c70f0a002400884fb098e02cc0a480d917b62f7c56d896b17ae049c32a92eb02ba210c41f809a81b3003c004814909f6106416f880d01ea1c343878ec521ea3b048a782e701b200ec57d40f5801e002427d841905be20340a48e831cfe445c88c90d70e120b9c06c8b1513c22bec585854f068e049c03d8f8f034d036616f93ad0c6a282461e8c570a9e0762008c00f0012204c00882ed0166106426380d91e7a1c3c0db40d9801e036486b870f029243d206cc00f049208f412180d90e1e52cc7ed907c81b342fc8f99088818f002410b813504f20b9c06380cb8012085c09a827905ce41ca059c0090122036463d8be7164e1b6c0598c4f019600ea059c0cb00122f9c0748aa705ba112c07a81550db61ca463c880f016503d632b8655154e03a462740d998f62c9c6648083075627aa048cb27144601740788091100633240418690812303c4046869101b20efc0ff809081b3500c065c71d19a1024600786db043a3344666871d0cd2192c03b80cf0d2200cc969408d8c963342036c2df003101760048b0b17b6016463d81bb00122f6c97186db00d90166585800f00122db45ed805919020f8c64280b519110166004800f17b60b7c17986170ca6522c10480631e6e02bc3f3889d190a21f434b852907fe172200cc419003100ee0a4865501950026007831b0011005e9c780008013003c156803b00122dc404887e70ed20362004c00f0076005c1568009035613ec0468c7b00ee2e1201dc00f0076005c1568059001206ac27d80ff19520234a358c7a8077003c00b805903564e2c9c7805d023600ea06cc00f0332016465480cf0832182c5ba4091811a005c0488b61001e00240d584fb00ee2dd2048c919001102360078017033200240d584fb0292106404687e901ea3f74421881b0612024406c40f5801224645b6408d801e01640d584fb108a21c47ee8579037200bc02e8000802f003c00b8059033200241c9800f01ea02341a1874b002e05ec4fb40f5801e02341a1805900121d2c0788104811b003c02c80090e96023407880f5067a04161ad802f0001023600b8009011a276456589f681eb003c5d682ad18f606640a4800901922a42048c00f0332016411c82bb00010236007819900b2005c1c98008810f020c1674059810e003c0488fd701ea01643b38017024a1064082813b271a34649c08fef0106023209dc00f0ece3f5c00b8fe1119e3e0c78083ff20f50496007894b0ece005c0d584fb20fa2a340cf4091801e3f5c07a80590ece00240ff8209024a32040488419055a003c00481ab09f6052a048c00f12960c5c0484125801e00241048767002e2c5a07ac00f0ece005c00480f504122c5c00480f5041204160078767001206ac27d8c8100ee337207ac009010e069400780f51fae021c3b3800906121fa44228c81001e00240d584fb0e963f747e784f109d62dcc09386a701a230dc54a812b04e103d60078767002e00240d584fb01ea0ab463d8b81192a0c1c50d40f5810e0024a3b800f010e00240d584fb02a202361568c7a810f003c3b3801700122c5c0b1800f0ece005c00493ad162d016600781ab00b21644038c0cd1775017612a823280b3) (ReplayFast.packedGroup 6 0x9960048db084c7002413c4261939a003a12fc00913790386070800e81ab0354007425d852e003a12dcf0f001d054e0048152827f002409f4255801232ca128c009052109360048cbc848b00249824241991e003a11fc0090c9908ee00483c0845f00241a8422b80122ef2112c00918a9088e00489ba83c700240f142218012462a10fcd59001d08769fc800e843351940074215801234ca108c00926dd083600493928417002451a41fd8012270a0fdd171001d07d6485800e83e74cec00741f180124b820f7ce9d001d07ae0048d9483cf4ac400741dd8e32003a0edc7a5001d076600488b083ab146c00741cf8a32003a0e5d191001d06de388800e836b1c2c00741b18e92003a0d6c705001d06ae377800e834f00244f141a5801227f20d1c009168d068600489fe833f00245a0419d80122f6a0cdc009179d06660048bd2832300245e8418d801227420c5c00906c906060048ad682ff002456d417d80122f8a0bdc623001d05d6313800e82e70024521416b80122d120b3c00905cd058e314800e82b31c3c00741518e26003a09dc717001d049638a800e81fb002453140df8012297a06bc0091685030e0048b48818300245f540bb80122fca05cc00917dd026e0048be681271c24007406f8e1a003a027c009149d00c60048b98805b003c01192b91e0a3cb41228f670c4e058c049800f0012005c3138235053608c40138f211e5a046496a810f1ab24c3c0aa946702da17d4010836504663bb47798f691e92029c055804f088a035c41185652285008e0078629004600b40f592b30cc21e147b3829f25ca00c2016c009001e3d9c78282451e5a0afc17381531aae0a5c9a34023801e18a401180c31e09008e00780230c52015c015cf671e2608fc7964023801e005c31488cf27021e147b38f130a3608fc2128f2d0b9a00ac38081c6801b0024007800b000a00b4006802300de015c5468cbd2702146c21290050b9a059c0b54057802e047402b406f8186417c120908880af005c020c00f001232f48028425075a00ac3808047258603e422c94ed000619e2015c00f001232f44604029801209ea011c00d005a00ac87a824121350036016802b001600a40078009000a4e3c97886ef004607d4485851b0e6a1ce4173800d084900a600290f50082003c00486ef21ea0da400b890b0e6a1ce43868425008e0eb42ff81c7005207ac0fa800d0b6604d4838404184424e2c12380c08063010449780ba805b00ac005809b001e00243138629002e1c2c3828005021e046407e909b2012412c65e82e70172064401681f7018200c402b876f250201bc01283f680df003c05c80170e16001403792d502fa05fc14a815680df003c13586271f7201bc0aa88cf07ed00b6004909b05ce09ac05c80df024a0a3c7dc802d2702015c0aa91fe824b002484d82e704d602e465e9305000a0134060803100ae1db43b7920b0f9a4a0409d9095024a079c680831f2606165415a90c0827709ac141828505023ee40ab806f02aa056481291d107a5049685986cf04d64254a2d81e727d62324812853126ce165487390bc81fb003c3138629002e1c14002804d271e4ae42fa81cf233608cc838900b209a43dc153803120a6015c3b682931bde1244877852f21e5030682f938f20e1026e015809b001e08e431386290c1203043298697113a21e498e8b3481eb22341fb40c193ce2b1a058c00905ce085c838409b847200ac3bf8609154a003c30486950c4e0602015c23d001600ac05880470136008c82d800f004e0efc00280170492090c6fd908920be1c1438586290c4e066c2fa83e522f6422c0608b230419026e007802b0492090c844809b20bd02ee11783f68163003c015851b084a189c121839720bd00ae015800a80a7014c007402b801e005c1688005049200ac02090bf00a71c14385931b0c5207dc0f780f52835010600781eb25724acc33085cd27161bbc1b681c7068e05cc4ba402b801e005c015813b084900ae0078045002e001438787050b9618a431381c72572223469f80fd021e046485d90090736055406c84f306c5002e0078151024a189c005916d1fed002e0588fed00a63b9400581eb2669002e0078151024a18a40298ee501623fb405d842702ea09ac10d91a3005601047fa800b268a0c2c3bd920b00ad02c6772805302ea0a3c0058151133202c402b8009001e0544092862900a62234313916b1ffe49e47f3817504fe3fa40f4828f001632f4135876d0ede1f349408b2b061651647fb40539fc605ec7f681250c1235ec0c5820900a62c2a0c5c009001e0544092862722d63ffc0c0c629018105ee7f182431dc905d6004800f02a2049431482e71fda085c7f1816380120b7c51a41258012003c0a881810a5206747fe817502f63fb47ef8125260a15947fd818b02c506060048ffd02ea3fb4982800f1ffa05d47f68181033a05442b2851503310606004819d1ffa05d47f693050302498c1fb4181801e3fec0c681511fa213cc0c0419d80123ff465e81751fd906660048151197a40120c6cffd02ea3fb409286171949062e2b681818a363fe20bdc00902ea3fb497082bf1dca09047f3417584923b920b1c617199105460b191f1001e05447fe85fb1fce188c0b18ee5075a523498b4163801e05447fe819f1fea100c772415182c605447f68009197a)))) (q (q (ReplayFast.packedGroup 6 0x4940d5824d07e900fe0238095010206c4092938f0d7a000404b801703d64e8c12a816705820384033828d005e00fc66d40978102077404a8096810302cc0408046812b011c0d58125036202cc040ca3900df106400b4047808e06ac0ed8175024a06c4058404780de02e404082df008e4362040c0810c1201bc59880b902c6336416f86531c9e170a040c06f03ba33340528ca909fa3212037c095015601bc0e5813b0e6a1afc0408ced0ba901be03781630103043c04a80ab01ea21aa037c10f012a02ac316932d10d602042e9801701de36bc1318ebf11f601ba087c37d012b08cc996886b1362000411380091e4a011c0b1841b082e223400b90d307ee128424d90db21aa15ac04a4047808e03bc24a856081f305d40ed40b181624a1400b8097066502c60d581250e6e1cd40ed80a50be604cc00b80470812526a052c0a50356076c09281750e6a1cdc07c80b1287e04cc00b40b1814a076c0ba824d1472005c92880b081f302942f981da814b3a1c07c810f049a02940a980170456080c08e4153894e054c0b1900482a73a1c08ecb31275a3362052c24d1472029400b410fa65a4e2c80d40f98ce603e488f839701f6093424a836081f70fd41fb8163111a2a6a07cc0f90ce644842f18fcd000103e612690d90d0a19cc8904097812e02c6058803308123ce2058d10b07fe3cfa052c0811e7e0ffc2b0910a810300cc20485611e7101be1f98025119e190a030c081015a100c94f405f80ba283a023c01708123c92022cc0d02fd00fe1aa8222805b11943f2828880571064059402388324a7a006c1b11b422bfc2cb400b802e002c0068119023a008c10f8599119e3492011c00b002e0474006802300c200ac01f802d0b9e011433183dc808b28ec13c80b0805b005c005811d005900fe00b800b023a00b40058017023a0034011806100be17ec022801700160474324802b164e31ec01f8ebb02c101167a990b7008a08f412890e8807f00ac63d800d002e002c08e802300c2017c0bd8649164e020c2018b811a3e1be2015c017001a002c08e802300c206b430481190f0a011c07c819d005601bc2018d1f1df615b47b280fb014a017c0bd8c8103ee236c01f8f051eee08243318af0814b003400b800b0f0a04740118061035a00ac07c806f0806046477d856d1eca03ec023819d0376347c087816d082a1824052817b190207dc46d803f1e0a3ddc1048af124d600f2052c017023a01840d6878515fe0e54467831f06820292015c153002e002c08e802a82a7005c006800b023a008c03085cf07ba198c063406f804603e4023800b002e0474006811920aa15b489a84a1033a06ec08790151d42105403081ad0f0a29d45b08a0b05c21be4324806e81f71284367825881f3002c00b811d001a011c011806101f2017c01640f99d7605ec64093ad1615011e00680170016047401180610c12104c7b180f9226600b402f85fb253e094402340f98a42421c121823921e242ec978938f02f6269206cc6531a61017e00b800d0f0a1d0c39a8061035a03641a7860901f2017c0238b271ec63c4c2098b05044e2afa07cc73500c20d3c7be804480bf003400b873500c203dc1a781ad0c121d0c3c280d9008e017c0178f1281ef197c31640d9846a08cc8cd93a1066a02ac1d0405f824e020c0238f631e263c14209820500be198453c40a582ae46940b88ef2805b003400b800b0056008c01681371d7e01840d68785021e046404f80f901f603dc9ad901f072a0e8417485db014a093410981ff05f24a7c06c839b191a29fc2b68dab164d03de0aa8ebf0f0a0c7c1a0802102ae05c407b815302da469481e84031de505b67768403202d054e1fa8d37049a4a7c1cd840309e63bb207bc34102ae01ec0b88f850101027e46783f280df0c7c0aa8341234a055c0b89036805b00ac006802d031601bc899912503fa104c112406f8316015c89484031e91015e0fe80830421011e2018c1902a500b60058017001a1e140118061035a00ac31685ed038e17ec01688cf25aa4e04022835f008e014e07b8c80808f020c0938c56808301040ce40459ea60ebc85b40418106049c0c8402d801600343c2802303660d040ab817100f61c7c4ed937d1f0a020407b8b8f0df22cba015c017001a002c0118061035a1e140158f8307ba26945e08253060206cc467402b804604dc00691f080470034005801700de06d40a48f672296100c89b83ad1f06011c199825b28b90036020802d0016003402b8f130e4a0c7c011801700563cb411b8f05008a374c446938d251a085c0299381079a07940f68f5302aa05b4790820f1dc1015e016800b001a015c006824d02ea16547b48245005a3c4c0058017021e097c7768f49061e039a02bcf130046027c782938d00ae4e02020c02d0016003401180171e2607540878eed03163d2418781cd03ea027c782938d00824e020fac785002e06b40ba824d05d20fda0e6c0091e59054e00b908902b2421a040c1cd226900b6005800d004600b49c7817503560afc95c82c503ea1cd439c816702a60a8a004c009010103ce00480f284f300244494277801210a20adc00902b5060e00483a4825f0024097400f8306003a13ac009067d09ce1f1800e83a3074400742038406003a136c009258504de09b800e84cf0bdc0074229801208a20c7c18f001d) (q (ReplayFast.packedGroup 6 0xaf400186cd0b5e516c016812d02d208a40ff80350422011464693ac806b516c6468431006a4e9c567932902fd00d645693ad178900b60c4807901d5001e00081ab036e1cdc08981190e72544c0098735045e06c401a816900fe001c00f82c502ee16cc0fd81f300960ce4a1e822d03fe48ac055834d005a089402483a90d16045a016c02d0752045c12480ad1e9615ac7a6402d844600fc2a784431ed6092487c40078002046400981ab036e1ce439a822f022600d40b4807901d601fc0e495130362181c25182ab0aca1c6c0d581b70e561ce439a822f01d6050c19c82e92a0207fc39b943d07e206c401681f3077e001c0af83bd083e38bc40084d50fd22114274865509fa313a003c0490072015c01f800680af0ea4346811680930534593403995720e6c2a78222805b06ac0db873707e206c49be945f07ca00b40304035835606dc39c80130e6a0a8416281430b5e00040d581b70e721cd400982a5079e086c02481b105420b1439b8119049e07fc0c48df1006a10941f6871b00ca00e4097403f83fa13f41114039807200fc0fe8ab8807f13f4003403984462ae201ac001035606dc39c873500260a941e7821b0092223415082c50e6e044c08c951302861b2c0c4812d03620f6c594943d1a4a05e40598419253e01a42098c6a802706ac0db81b10372004c63d8b2704f21b6404d837910121f8c01a946306062924354865729a900d60d8873503fe07ec51d4013800206ac0db811900ae06c401a801307da0d3408981b9007e00e202bc1b10e721cdca8a8214807f06ac0db81b1006a098c1f6834d007d011e16f819c807f059c023856b007e3cc487f8e6716f22c5412386892951011e0b381ab036e1cd40658007032a07ea01fc4fd0ad62db45488b0b1cce034201cc16704c6402c87890f309e62de407f8b1508022a62009c167006a06ac0db81b100720884a66940d042e004c0c58263026a41d48358617042100e601a81ab036e06c439c87370e6a06e41f691ab0e3637f449784b903a610c401c82c528762c8c6468457101222bc42292d1047d00e60d581b70e6a46ac497821702ce256201ac1ab036e06c4038816704c600d401c90f5081a3cb201cc409080e3cca01acf2f21e2102c87d402f8fc620240d8854704e2015c96f4025807a4eb4083401782c64f42000c001005e075401a8001005e04440d5801702a21cdc8cb81150e720614395803f03aa05040e78039004a46cc037810a802f00bc00081cf03aa465c02391b3021602a49f9801700fa1e541f783b7037a0f9a03ec02f03aa0004023810b048a00fc290886a808f10e400080e301ca0b0a01fc03f0bf600fc0d5802f0002045408881cf03aa465c0a887370e72061402391b3021603cc037c0a90f2a377408683f0808f000401f81ab02a21cac07180e5040d00fe09e8000804b1e5401280e301ca2f0469283e70586043201cc001005e044468b802501e500d61f983f5004a02a4085402788f2078403e4001805e0754000401f8e721cd41628187057e4b9413b4001804e000400f803f005e00e412085af02f600d439a85d50156377201cc02f18f62c9c27d803900de131c00b808f186a2d5c0238c4680df152c331807f090100e60b38217147609e48344027807e022c00f8001007201bc1a9822d004e345a01cc141007201ba023c08317ba522a01cc02f098e28e421c886b042e26c404981de806b07448f98140800300bc0ea801f007e011c2638017006a00048cd938f22b6008401c4047803e0aec2a58439005e011c0ef807f01d2198c0498a69111a33c2023c167136221ac31680f723de174c6f24039802e106411290d0806b023c20c83111891007e00f808b029200e4023809f007e022c01a802b002d011e0d582410b5e05ec39a872b06da3fca01cc03f003e022c0768039048216bc0bd81410e6a17540528138807303b401f808b01b2000401a801708322c9c63d80f1143900d601f808b0101007e01f80470116007c01c805f005e13ec07082f3010e51bc01a814a810f32a40678087194903865938b31162a2cbc11386eb1fba1f142f44039805e13ec082840f01c22b2401c8ac681c3021c070401f8116011c07680d9000218b407a8105003e103c041910f1a3229a207ac2270859036601f8233014b0884090408b83aa00ba023c02f03aa00bc01f804701260294593803d0116020c1d5910f1e862f0468c905b2102056c12190dc814b00fc05283ab01b1029601784fb020e2c5c0704047835600fc01784fb02a218240ba8047014a036408380e181c201b60a580ef16e601b40b540efa8de070407f40e1942227c4a378a1a81b3194c06c8c7b033a106406940d9841202c60419390814b05d401784fb164e00f4045808309e2210c420887d02ea020c30480d8812b020c3298690808f00fc0d5815102ea011c593803d0116020c304802f09f6194c44d86aa8117277c0c0806d1621011e58b80ed007e08240238017010309940904047805e13ec3298419011631ea01fc1cf005f020401f804701f202540ee938f000202941138b79171213f401740a5999a32a45c884fd0c5d025601f81630c12011c07c938f000202541138097959a02dc5c74081814a020430481dc8103020488f409599b22e446708aeb16610206023803f01f24e3c12680fa807f00fc02380a50362) (ReplayFast.packedGroup 6 0x5471694ce802b0054012403585be1c747318e6f0c22533c6448cad04e613f4668402d801e1c7405d4025801e005e38e86a504d23372007c00f002e4eb46404017a75a009400b800f0012034466480c1155a0b7ca5493f126fa00b45144025802e003c012811d0006002436d81350412332406082df27e228a4016937d18ae231455986f90076215410880ed03aa099c1a5873719ba06fca52402d801e03040048c33035100960078009004a082401980c0804b089c30882f311d61f2412582df1e6e030200cc2630059005e130800f001206ac9d680c100663362007c009000e003c33080190362098413981ef0d7a1afc0ff821922ea01641df94630fce1fa43e58845002e0094113824b05be03fc0d781a0804b32a40d78a2c802f052400b80390c220dec72a4019801e002400a8037004a00f401a8018807b184405c4019807a184400c4035801e0054012803d006e002407480390db6184432a82df19521be499e94d509fa24140768035178d00f63088c84804b003c01b8d57002a08c400386db004a03a401e80470c6a30c201ec0090db600fc27e90c5044e04a401e80b8807f03fc61e803d85be18d201bc0150012026c66680b519a100960078d57002a08c4004800705e6017c0128a23011a2622012c0090032089c86284fd004a285200ccca906f651ba00ac661000e04dc12e81f30e720eb41178011842616bc09b872b0356071c001812302120052007c009000e1b6c00c8037007a06ac2d781370e6a1cac044926d03e6051c0ff83bf09a6518c3f487eb108a1ca49a68a7f09d20044007403d807a53444864037803209cc01e8205006d00f63088ab0806f001c00c8149002229fc01b40398c22316a01bc00928c61fac01b80588033001c00c827300723e8c2a38011001900e6004826302ce29fc2b482f30db623144398827121a2ffc45087ed1012475454880fd122a2a645418ab1096612a4336810125a23c24194401982ce098c004800721f61b6c007801114fe21bc4868769154e03f41758a82801f002400780b280233e8c1ea940d0289003e20980d11521001e0ea81cf0022197c7d1800707e500260618009001e2e24a7b93ad00722e3c0ea8b7902920064064801113ee03a452640398072192c5c940398186003c9d68b8f1712002436d80390b5e2e44073842a807322bc4228b6d007205243088b9116f2099c27e887525d500e60618635279a2d7c00b8418801f073c13081ab0d7e2e44a7b80971722184401c8b5f0caa030c5b686db001e07142a48f6c8073197c2a380171c4500d60dc834a806702d466e402d826a04fa013c1610d4e1aa496b402581e203ba011c0f100d9007e20c808f033500060f38000802706d4000400b82b20002001c001003e004c001817502f6177c1ee85f30bf6002c012802d004e00cc0b3918704da093492c82bd04d60a9ca1e80231e8e3c7c4c08423061e044c7754023881244e4865912d03d22cac31e848f004500ce794840921d100b685b84091e21009e005800302ea004c0bd801f07ba17cc11e8f530d0e3d6a012c0010016000c0ac817502f6007c1ee85fb1eaa42e4012823d21d50096000800302ea007c0bd83dd0be6002c0ac913d002617ec85c82b92266122c2ef82d102ce461c866826b03d250f48978b2b0c7a008e3eb88050ce1002e000800302b205d40bd801f0bf617cc016802300160ffc7978f151ede059c8c382bd04d63c8ca1e81e91ebe515480e8b2a80170004011800302f605d400f802d02b2004c2fd85f30c12002c8788051217645348c3826d049a496402a90cf225250f40899141063a05b2011c00302f605d400f80130066002c2738052803f0004009800302ea05ec0ac801f0d8e1b243c38785006609bc3c1804317a9007e000800302f600f401f802302b2151c00981b50b2e05d40d580250cc6009c24e801e804b00d40004023807a00fc009800302f606e40ec81e3044200e4011805d004a1c844fc4023800205d40bd81590356011420985fb004501163318b27177e1c840398e5101e204c43f4812b0f62009c0b282f500d639f468c89a5260100fe0008013000605d40bd81b5037210c401f803904e204ac38f80250e3e01140248b2701e2200c04a807480931c7c20c8413001630ec050404580e6289420c841323f5010602e89d2807f00040018175002605ec0da815900ce031a01ec001000606d40ef80398002004c001803582ea05ec0ac80c6805b0b7c0204013800603340098102805300f408d810680270004066800302ea06d40d5849506d6004c138801f83160c8c17040138026000c0bd8b2280270004001925502ea129c0bd81590c1206e4131801f042e004c83984031dfd007e000800302f6098c10b817524aa125425386090372004c928906c80271544105400781aa3e8c0c740038002047c0d581b70362004c00181e3044219e401481ab036e06c4009801f000e000c11081e303b21ce439a822f0e5619e4157860704ea16dc06280cd054a4e34100842504b1001e0d581b70362000c11081e3002619e40038029835600a2003c0070006062c0d581b703620764009801f1571001e0d581b70362000c11081e3002606ac33c8c8d000e00a66ab85af2469001e02293ad0421000e0008013035606dc39c8735045e04640898737000e0b44126802903e2))) (q (ReplayFast.packedGroup 5 0x129c0168653005100b610480070c12020c44f402b800e1824007801f041202c463d841901b5007e00980070c12030400f819d001200ac0418175005a0a640c1402d800e03040ce802b010605d4004800f08c60692015c013001e030410480070c12194c00f819d001219942e488810fd600ac0ba803105324fec0d2402b801e030400f8653000e182410485c911021fac0128003005608240ce948b061203b40789185034d00ae00980250006030432980070c12003c10485c911021fac3ef8665003e112c0ce8167042e0c24078802b009e0a640c6402b800e067416d827d043a411c2098d4a8043020c0078209000e18249c8401f8182001c304819d003e020c4f5800e803f001c304819d0012003c0ba81970331002601580350182004c010800901d2007ca728001800207e200fc0150056008400480e9003e067c0ce86550a9201ec05180d6803f004c003800b01d2198400a8347033a177c11382570ef20864a72801f098e01ec85d8413033622140be4009801200ac007823b0c1a02ea004c035001200ac0b54009801e00b4015819d002a00f40ce80f1001100ce093815c805b069c015c00f0db600dc0038609005600e40158037016a28ba015c013001e008401986610bbe0d1c0748257005a089c3bc82191f1e01ec38f8015044e001c00586db0076131c059802b1862104c85d402d801e1b6c16f80070c1200b45c9403985be00b44fa40378026003c0108033002a001c30481550db60b7c01b8809113a4f2c06e802d1726360c62f809100ce2f22016c64b005900de009805d01e21b6c3f1883f05aa3c2418292db276e1abc09384eb16b6104c59d8067170900ce01a8033171d008601c80210082003c01b818d01e205cc30680de807b0d5407f4037949a02d455a40218026059c01a85df001e1b6c1318037002a00e452680fd044e360c52b94ef00422a0c706803a8073003c13180070c121b6c5658657005a2e4a01bcaad15962e3a009c013000d00d605b800e804b18b4003400f800e003c597817f02f62cc40b78acc801f001c01281751662194c00786090dae2cd4016c71d0cd22282012c02501062c2a012c0070c12075a00cc175000d00560b180068023002c003400f85be05fa004c0770345001e0048acd161605fc36c82df166a4ea432580b5166206ac1308b27000e2cbc30b8019001e0b545b194d50c6a22741df81bb15f632dc4f0400f80122cd40038b2f0c2e1782003c00902fe0b7c59a864b159a2c2c36c80b516624cf456793a91272001c2d781370e6a1ce493681f3029e07fc1d69517013200445204009805a00240128007001e00d40b38d5725e2) (q (ReplayFast.packedGroup 4 0xb4c194400d8022000c00f800f001202bc000800300263362001c0150003000c003817b001202e4001800702f600240068c5900120034001800702f6000400b80210432006c0078c5b006628b2010c023001a000c003817b001229f40108ab08047000c003817b00122e42010c003001e003416f800702f60024a748c5b0fce1da404e400d8006005c003817b0016151c0108085001900860078003000e05ec00480e90725006e001800702f6002464240178006001c0bd800b001e1b6c00480b9190a2e4405982df082610649f88a2d002e008c62d84c71d7600ea00bc003000e05ec00480b30832321420980b905be002c106818b21c628e48944003801e005c014802d004a00ac001802102aa003c00f86db05be00ec017821702ce04d455690470cae006c63c402f81da461462b4029805a00940018021001e007c36d803b03862ab41a38c57004e00a4331807f014e091405f402da75a003a015c021001e007c640865301a6129c20c821f18f50086010805e8027004c133402980260b8a013c01303bd008e00994ee804300840838023001e28a462b81270caa0572011c029145200a4083802306aa3292011c029020e007c00780f1004e001c0058a6b019603c417990211e1200bc0114029804a004c01580070016007c00780032942) (ReplayFast.packedGroup 2 0x100320024007801100263214001837b19521354275805b108d000e001800f0022004c642800d000a001c00586530196082401383c918b5004e0018cd88023000c66c800d0006003c1048c85003e0134003860905be194c03180d30f92202444e80bd04964b7c96883b90572064c2b8848b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39290 : (runProg 6 (evenMask 217) (s39290,get4 s39290 0) p39290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h68 h76 h84 h90 h91 h99 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,Z7173,(R u1 Z4 1)⟩,⟨(R u20 Z866 20),Z4997,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1832,(R Z5665 u106 106),Z1832,Z1832⟩,⟨(R u99 Z2656 99),Z6390,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z294,Z3783,(R Z7529 u28 28),Z294⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨Z1975,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1975,Z1975⟩,⟨(R u56 Z2882 56),(R Z6550 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z512,Z4203,(R Z7736 u28 28),Z512⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5375 u90 90) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2245,(R Z5972 u68 68),Z2245,Z2245⟩,⟨Z3104,(R (R Z6796 u28 28) u68 68),Z3104,Z3104⟩⟩,⟨⟨Z699,(R Z4537 u117 117),Z699,Z699⟩,⟨Z1638,(R Z5488 u91 91),Z1638,Z1638⟩,⟨Z2486,Z6164,Z2486,Z2486⟩,⟨Z3380,(R Z6891 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z7309,(R u65 Z30 65)⟩,⟨Z917,Z5040,Z917,Z917⟩,⟨Z1858,(R Z5698 u117 117),Z1858,Z1858⟩,⟨(R u20 Z2686 20),Z6430,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z324 71),Z3829,Z7587,(R u71 Z324 71)⟩,⟨Z1126,Z5292,Z1126,Z1126⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5803 u107 107) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2940 57),Z6611,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4272 u90 90),(R Z7765 u28 28),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1459,(R Z5397 u90 90),Z1459,Z1459⟩,⟨Z2308,(R Z6012 u68 68),Z2308,Z2308⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6824 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4636 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,Z5524,Z1657,Z1657⟩,⟨Z2506,Z6236,Z2506,Z2506⟩,⟨Z3430,Z6923,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z7391,(R u65 Z67 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1908,(R Z5728 u117 117),Z1908,Z1908⟩,⟨Z2740,Z6476,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z343 7),Z3866,Z7626,(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R (R Z5837 u63 63) u127 127),Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z6681,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,(R Z4327 u91 91),Z7833,Z631⟩,⟨(R u126 Z1536 126),(R Z5432 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),Z6050,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3207 126),(R (R Z6845 u28 28) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4707 u63 63) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1720,(R Z5573 u117 117),Z1720,Z1720⟩,⟨Z2581,Z6296,Z2581,Z2581⟩,⟨Z3500,Z6983,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3750,Z7497,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5245,Z1070,Z1070⟩,⟨Z1952,(R (R Z5752 u63 63) u127 127),Z1952,Z1952⟩,⟨(R u126 Z2816 126),Z6516,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4075,Z7699,(R u65 Z424 65)⟩,⟨Z1210,(R (R Z5354 u90 90) u107 107),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z6726 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4423,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1582,Z1582⟩,⟨(R (R Z2450 u107 107) u127 127),Z6100,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3325,(R Z6872 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1761,(R (R Z5631 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2614,Z6348,Z2614,Z2614⟩,⟨Z3563,(R Z7085 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z7222,(R u1 Z11 1)⟩,⟨(R u20 Z879 20),(R (R Z5011 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1836,(R Z5673 u107 107),Z1836,Z1836⟩,⟨Z2666,Z6404,Z2666,Z2666⟩⟩,⟨⟨Z298,Z3801,Z7559,Z298⟩,⟨Z1109,(R Z5270 u106 106),Z1109,Z1109⟩,⟨(R u7 Z1986 7),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2890 56),(R Z6558 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u76 Z520 76),Z4223,(R Z7743 u28 28),(R u76 Z520 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5380 u90 90) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2253,(R Z5980 u68 68),Z2253,Z2253⟩,⟨Z3114,(R Z6806 u68 68),Z3114,Z3114⟩⟩,⟨⟨Z703,Z4548,Z703,Z703⟩,⟨Z1642,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1642,Z1642⟩,⟨Z2490,Z6180,Z2490,Z2490⟩,⟨Z3386,Z6896,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3671,Z7338,(R (R u65 Z34 65) u67 67)⟩,⟨Z943,(R (R Z5046 u63 63) u127 127),Z943,Z943⟩,⟨Z1873,(R Z5710 u106 106),Z1873,Z1873⟩,⟨Z2706,Z6440,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z331 71),Z3833,(R Z7592 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5299 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2033 56),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2944 57),Z6628,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4284 u90 90),Z7787,(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1472 u30 30),(R Z5403 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2318 u46 46),(R Z6022 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6831 u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4647 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),(R (R Z5547 u106 106) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6248,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,Z6931,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7413 u28 28),(R u65 Z71 65)⟩,⟨(R u20 Z989 20),(R Z5215 u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1923 u117 117),Z5733,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6488,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z364 71),Z3875,(R Z7647 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5322 u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R (R Z5842 u63 63) u127 127),Z2078,Z2078⟩,⟨(R u121 Z2960 121),Z6690,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z644,(R Z4363 u91 91),Z7838,Z644⟩,⟨Z1553,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6058,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3302 126),(R Z6851 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1729,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1729,Z1729⟩,⟨Z2586,Z6308,Z2586,Z2586⟩,⟨Z3509,Z7014,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3757,(R Z7512 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5249 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,(R (R Z5759 u106 106) u107 107),Z1957,Z1957⟩,⟨(R u56 Z2826 56),Z6524,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4099,Z7707,(R u65 Z431 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5358 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),Z5899,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3032 57),(R (R Z6754 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,Z4447,Z680,Z680⟩,⟨(R Z1603 u127 127),(R (R (R Z5469 u91 91) u106 106) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2454,Z6118,Z2454,Z2454⟩,⟨Z3335,(R Z6877 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4956 u91 91) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1792 99),Z5638,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2637 u35 35),Z6358,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3569,Z7113,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7254 u28 28),(R u1 Z17 1)⟩,⟨Z897,(R Z5023 u107 107),Z897,Z897⟩,⟨Z1844,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1844,Z1844⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6409 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3809,Z7567,(R u7 Z314 7)⟩,⟨Z1115,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z5794 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6572,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4239 u117 117),(R Z7747 u28 28),(R u76 Z576 76)⟩,⟨Z1359,(R (R Z5384 u90 90) u107 107),Z1359,Z1359⟩,⟨(R Z2267 u12 12),(R (R Z5990 u28 28) u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3118,(R Z6810 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z710 7),(R Z4583 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1649,Z1649⟩,⟨Z2498,Z6192,Z2498,Z2498⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R Z7357 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5056 u63 63) u127 127),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1885,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1885,Z1885⟩,⟨(R (R Z2718 u84 84) u120 120),Z6446,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z3854,(R Z7596 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),Z5818,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2948 57),Z6664,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z609,(R (R Z4300 u90 90) u117 117),Z7806,Z609⟩,⟨Z1487,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1487,Z1487⟩,⟨Z2334,Z6030,Z2334,Z2334⟩,⟨(R u126 Z3199 126),(R Z6836 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4668,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5557 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6260,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3456,Z6947,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R Z7448 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z5224,Z1032,Z1032⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨(R u62 Z2781 62),(R Z6496 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,Z3879,(R Z7688 u28 28),Z387⟩,⟨Z1182,(R Z5341 u90 90),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2964 121),Z6702,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z650,(R Z4387 u107 107),Z7849,Z650⟩,⟨Z1559,(R (R Z5450 u91 91) u117 117),Z1559,Z1559⟩,⟨Z2412,Z6068,Z2412,Z2412⟩,⟨Z3317,(R Z6857 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z794,Z4924,Z794,Z794⟩,⟨Z1741,Z5602,Z1741,Z1741⟩,⟨Z2599,Z6320,Z2599,Z2599⟩,⟨Z3521,Z7048,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z269,Z3762,Z7517,Z269⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨Z1965,(R Z5766 u106 106),Z1965,Z1965⟩,⟨(R Z2851 u63 63),Z6528,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z459,Z4115,Z7723,Z459⟩,⟨Z1235,(R (R Z5363 u90 90) u106 106),Z1235,Z1235⟩,⟨(R Z2162 u46 46),(R Z5915 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6771 u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z685,Z4487,Z685,Z685⟩,⟨Z1614,(R (R Z5474 u91 91) u107 107),Z1614,Z1614⟩,⟨Z2472,Z6128,Z2472,Z2472⟩,⟨Z3353,(R Z6881 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z847 65),(R Z4960 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5648 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2644,Z6368,Z2644,Z2644⟩,⟨Z3589,(R Z7132 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7294,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R Z5035 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1849 99),Z5691,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2680,Z6416,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),Z3825,Z7579,(R u71 Z318 71)⟩,⟨Z1121,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R (R Z5798 u107 107) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2935 57),Z6588,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4256 u90 90) u91 91),(R Z7761 u28 28),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),(R Z5392 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2287 76),(R Z6000 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3123,(R Z6818 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4608 u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,Z5516,Z1653,Z1653⟩,⟨Z2502,Z6224,Z2502,Z2502⟩,⟨Z3424,Z6918,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,Z7375,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R Z5200 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1895,(R Z5720 u107 107),Z1895,Z1895⟩,⟨Z2731,(R Z6456 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z339 7),Z3861,Z7608,(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R (R Z5827 u63 63) u127 127),Z2057,Z2057⟩,⟨(R u121 Z2952 121),Z6674,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z625,(R (R (R Z4312 u63 63) u90 90) u127 127),Z7811,Z625⟩,⟨Z1497,(R Z5423 u91 91),Z1497,Z1497⟩,⟨Z2344,Z6042,Z2344,Z2344⟩,⟨(R u126 Z3203 126),(R (R Z6840 u28 28) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z758,(R Z4680 u117 117),Z758,Z758⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5565 u63 63) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2560,Z6284,Z2560,Z2560⟩,⟨Z3471,Z6966,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z194,Z3737,Z7489,Z194⟩,⟨Z1049,Z5235,Z1049,Z1049⟩,⟨(R Z1948 u46 46),(R Z5743 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2789 62),Z6504,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4059 u90 90),(R Z7693 u28 28),(R u65 Z415 65)⟩,⟨(R u20 Z1193 20),(R Z5347 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2091 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6712,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,Z4400,Z654,Z654⟩,⟨(R Z1577 u63 63),(R Z5459 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2429,Z6084,Z2429,Z2429⟩,⟨Z3321,(R Z6861 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z798,(R (R Z4936 u63 63) u127 127),Z798,Z798⟩,⟨Z1754,(R Z5615 u106 106),Z1754,Z1754⟩,⟨Z2610,Z6334,Z2610,Z2610⟩,⟨Z3528,Z7070,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z290,Z3776,(R Z7522 u28 28),Z290⟩,⟨(R Z1100 u30 30),Z5261,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1971,(R Z5772 u106 106),Z1971,Z1971⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4195 u91 91),Z7727,(R u76 Z467 76)⟩,⟨(R u57 Z1250 57),(R Z5371 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u35 35),(R Z5956 u68 68),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6783 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z692,Z4524,Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6148,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),(R Z4969 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5659 u117 117),Z1818,Z1818⟩,⟨Z2648,Z6382,Z2648,Z2648⟩,⟨Z3595,Z7163,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R Z7178 u28 28),(R u1 Z5 1)⟩,⟨Z869,(R Z4998 u117 117),Z869,Z869⟩,⟨Z1833,(R (R Z5668 u106 106) u117 117),Z1833,Z1833⟩,⟨(R u99 Z2658 99),Z6392,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z295,Z3784,Z7541,Z295⟩,⟨Z1105,(R (R Z5267 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1976,(R (R Z5779 u106 106) u117 117),Z1976,Z1976⟩,⟨(R u56 Z2884 56),(R Z6551 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4215 u106 106),(R Z7739 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5376 u90 90) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2247,(R Z5974 u68 68),Z2247,Z2247⟩,⟨Z3105,(R Z6800 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z700,(R Z4539 u117 117),Z700,Z700⟩,⟨Z1639,(R Z5489 u91 91),Z1639,Z1639⟩,⟨Z2487,Z6168,Z2487,Z2487⟩,⟨Z3382,Z6892,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z919 20),(R (R Z5041 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1861,(R (R Z5701 u63 63) u127 127),Z1861,Z1861⟩,⟨Z2694,Z6432,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),Z3830,(R Z7588 u28 28),(R u71 Z325 71)⟩,⟨Z1127,(R Z5294 u117 117),Z1127,Z1127⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5805 u107 107),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2941 57),Z6614,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4275 u90 90) u106 106),(R Z7768 u28 28),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1461,(R (R Z5399 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2310,(R Z6014 u68 68),Z2310,Z2310⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6825 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4643,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,Z5527,Z1658,Z1658⟩,⟨Z2507,Z6238,Z2507,Z2507⟩,⟨Z3441,Z6926,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z7393,(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R Z5209 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1919,Z5730,Z1919,Z1919⟩,⟨Z2741,Z6480,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z344 7),Z3868,Z7627,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R Z5319 u90 90) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z5838,Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z6682,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,(R (R Z4335 u91 91) u107 107),Z7834,Z632⟩,⟨(R u126 Z1541 126),(R Z5436 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z6052,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3208 126),(R (R Z6846 u28 28) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z782,(R Z4716 u117 117),Z782,Z782⟩,⟨Z1723,Z5575,Z1723,Z1723⟩,⟨Z2582,Z6300,Z2582,Z2582⟩,⟨Z3501,(R Z6993 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3753,Z7499,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5246 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1953,(R (R Z5754 u106 106) u107 107),Z1953,Z1953⟩,⟨(R u126 Z2818 126),Z6519,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4079,Z7701,(R u65 Z427 65)⟩,⟨Z1222,(R Z5355 u90 90),Z1222,Z1222⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5868 u63 63) u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z3020 57),(R (R Z6738 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4431 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),(R (R Z5465 u91 91) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2451 u127 127),Z6104,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3326,(R Z6874 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z808,(R Z4953 u91 91),Z808,Z808⟩,⟨(R Z1762 u106 106),(R Z5634 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2620,Z6350,Z2620,Z2620⟩,⟨Z3564,Z7090,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,Z7243,(R u1 Z12 1)⟩,⟨Z881,(R (R Z5012 u106 106) u107 107),Z881,Z881⟩,⟨Z1837,(R Z5674 u107 107),Z1837,Z1837⟩,⟨(R u56 Z2667 56),Z6406,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z304 7),Z3803,Z7560,(R u7 Z304 7)⟩,⟨Z1112,(R Z5272 u106 106),Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2891 56),(R Z6560 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4224,(R Z7744 u28 28),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1352,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1352,Z1352⟩,⟨Z2254,(R Z5984 u68 68),Z2254,Z2254⟩,⟨Z3115,(R Z6807 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z704,(R (R Z4551 u63 63) u127 127),Z704,Z704⟩,⟨Z1643,(R Z5494 u91 91),Z1643,Z1643⟩,⟨Z2491,Z6184,Z2491,Z2491⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7344,Z35⟩,⟨Z956,(R Z5047 u117 117),Z956,Z956⟩,⟨Z1876,(R Z5712 u106 106),Z1876,Z1876⟩,⟨(R (R Z2714 u84 84) u120 120),Z6442,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z3835,(R Z7593 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2038 56),(R (R Z5812 u107 107) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2945 57),Z6654,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4288 u90 90),Z7794,(R u76 (R Z598 u68 68) 76)⟩,⟨Z1475,(R (R Z5404 u90 90) u117 117),Z1475,Z1475⟩,⟨(R Z2320 u46 46),(R Z6024 u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3195 126),(R Z6833 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4648 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1669 1),(R Z5549 u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2524 57),Z6252,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3449,Z6934,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3719,Z7418,(R Z87 u68 68)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5218 u91 91) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1924,(R Z5734 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6492,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z3876,Z7662,(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R Z5843 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2961 121),Z6692,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z646,(R (R (R Z4368 u63 63) u91 91) u127 127),Z7844,Z646⟩,⟨Z1554,(R (R Z5444 u91 91) u106 106),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6060,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3303 126),(R Z6852 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z787,(R (R Z4731 u63 63) u127 127),Z787,Z787⟩,⟨Z1732,(R (R Z5586 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2590,(R Z6312 u28 28),Z2590,Z2590⟩,⟨Z3512,Z7024,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3758,Z7513,Z247⟩,⟨Z1076,Z5251,Z1076,Z1076⟩,⟨Z1960,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1960,Z1960⟩,⟨(R u56 Z2828 56),Z6525,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z436,Z4100,Z7708,Z436⟩,⟨(R Z1232 u120 120),(R (R Z5359 u90 90) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2159 u46 46),Z5902,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3033 57),(R Z6756 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z681,(R (R Z4465 u63 63) u127 127),Z681,Z681⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5471 u91 91) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2459,Z6120,Z2459,Z2459⟩,⟨Z3341,(R Z6878 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4957 u91 91) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1794 99),(R (R Z5642 u63 63) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2640,Z6360,Z2640,Z2640⟩,⟨Z3570,(R Z7118 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7255 u28 28),(R u1 Z18 1)⟩,⟨Z909,(R Z5027 u107 107),Z909,Z909⟩,⟨(R u99 Z1845 99),(R Z5683 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2677 56),(R Z6410 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3820,(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨Z1116,(R Z5278 u107 107),Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6580,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4247,(R Z7754 u28 28),(R u76 Z578 76)⟩,⟨Z1360,(R (R Z5388 u90 90) u107 107),Z1360,Z1360⟩,⟨(R Z2268 u12 12),(R (R Z5991 u28 28) u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3119,(R Z6813 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z713 7),(R Z4584 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1650,Z1650⟩,⟨Z2499,Z6200,Z2499,Z2499⟩,⟨Z3415,Z6901,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R Z7359 u28 28),(R u1 Z39 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5193 u90 90) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1888,(R Z5717 u107 107),Z1888,Z1888⟩,⟨Z2722,Z6448,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z336 7),Z3858,Z7600,(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5308 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2046 56),(R Z5819 u117 117),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2949 121),Z6666,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z620,(R Z4307 u90 90),Z7808,Z620⟩,⟨Z1490,(R (R Z5413 u90 90) u117 117),Z1490,Z1490⟩,⟨Z2336,Z6032,Z2336,Z2336⟩,⟨(R u126 Z3200 126),(R Z6837 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4671 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6272,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3458,Z6950,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3732,Z7456,(R u20 Z157 20)⟩,⟨Z1044,Z5227,Z1044,Z1044⟩,⟨Z1937,(R Z5739 u117 117),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6498,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R Z7689 u28 28),(R u1 Z389 1)⟩,⟨(R u20 Z1183 20),(R (R Z5343 u90 90) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2083,(R (R Z5852 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2965,Z6704,Z2965,Z2965⟩⟩,⟨⟨Z651,(R Z4388 u107 107),Z651,Z651⟩,⟨Z1564,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1564,Z1564⟩,⟨Z2423,Z6080,Z2423,Z2423⟩,⟨Z3318,(R Z6858 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z795 76),(R Z4927 u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1744,Z5603,Z1744,Z1744⟩,⟨Z2602,Z6328,Z2602,Z2602⟩,⟨Z3522,Z7055,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z270,Z3763,Z7518,Z270⟩,⟨Z1088,(R (R Z5257 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1966,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1966,Z1966⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6530,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z460,(R (R Z4119 u63 63) u127 127),Z7724,Z460⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z5930,Z2196,Z2196⟩,⟨Z3071,(R Z6774 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z686,(R (R Z4511 u63 63) u127 127),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5475 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6130 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),(R Z4961 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u99 Z2645 99),Z6370,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3591,(R Z7135 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z7295,(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5036,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 Z1850 99),(R (R Z5692 u63 63) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u20 Z2681 20),Z6418,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z320 71),Z3826,Z7583,(R u71 Z320 71)⟩,⟨Z1123,(R Z5288 u117 117),Z1123,Z1123⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5800 u107 107),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2936 57),Z6592,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4260 u90 90),(R Z7762 u28 28),(R u76 Z585 76)⟩,⟨(R u76 Z1439 76),(R (R Z5393 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2288 76),(R Z6008 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3124,(R (R Z6819 u28 28) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z720 7),(R Z4615 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,(R Z5517 u117 117),Z1654,Z1654⟩,⟨Z2503,Z6226,Z2503,Z2503⟩,⟨Z3425,Z6919,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z7383,(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R Z5201 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1897,(R (R Z5721 u107 107) u117 117),Z1897,Z1897⟩,⟨Z2732,Z6460,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z340 7),Z3862,Z7623,(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R (R Z5831 u63 63) u127 127),Z2058,Z2058⟩,⟨(R u121 Z2953 121),Z6675,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z626,(R Z4316 u91 91),Z7813,Z626⟩,⟨Z1498,(R (R Z5427 u91 91) u117 117),Z1498,Z1498⟩,⟨Z2345,Z6044,Z2345,Z2345⟩,⟨(R u126 Z3204 126),(R (R Z6842 u28 28) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z774,Z4688,Z774,Z774⟩,⟨(R u65 Z1703 65),(R Z5568 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z6286,Z2563,Z2563⟩,⟨Z3472,Z6973,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,Z7490,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z5240,Z1051,Z1051⟩,⟨(R Z1949 u46 46),(R (R Z5746 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2790 62),Z6512,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4060 u90 90),(R Z7694 u28 28),(R u65 Z418 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2093 57),(R Z5858 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6713 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z657,(R Z4408 u117 117),Z657,Z657⟩,⟨(R Z1578 u63 63),(R (R Z5460 u91 91) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2431,Z6086,Z2431,Z2431⟩,⟨Z3322,(R Z6862 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z799,(R (R Z4937 u90 90) u91 91),Z799,Z799⟩,⟨Z1757,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1757,Z1757⟩,⟨Z2611,Z6338,Z2611,Z2611⟩,⟨Z3530,Z7073,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z291,Z3778,(R Z7523 u28 28),Z291⟩,⟨(R Z1101 u30 30),Z5262,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1972,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1972,Z1972⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6538 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4196 u91 91),Z7728,(R u76 Z477 76)⟩,⟨(R u57 Z1251 57),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,(R Z5960 u68 68),Z2242,Z2242⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6788 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z693,Z4527,Z693,Z693⟩,⟨Z1634,(R (R Z5484 u91 91) u117 117),Z1634,Z1634⟩,⟨Z2481,Z6151,Z2481,Z2481⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4978 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z5661,Z1829,Z1829⟩,⟨(R u99 Z2649 99),Z6383,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3596,Z7164,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7203,(R u1 Z6 1)⟩,⟨(R u20 Z875 20),(R (R Z5001 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1834,(R Z5670 u106 106),Z1834,Z1834⟩,⟨(R u99 Z2659 99),Z6394,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z296,Z3786,Z7544,Z296⟩,⟨Z1106,(R (R Z5268 u106 106) u107 107),Z1106,Z1106⟩,⟨Z1977,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1977,Z1977⟩,⟨(R u56 Z2885 56),(R Z6554 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4216 u106 106),(R Z7740 u28 28),(R Z515 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5377 u90 90) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2248,(R Z5976 u68 68),Z2248,Z2248⟩,⟨Z3106,(R Z6801 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z701,(R Z4540 u117 117),Z701,Z701⟩,⟨Z1640,(R (R Z5490 u91 91) u117 117),Z1640,Z1640⟩,⟨Z2488,Z6172,Z2488,Z2488⟩,⟨Z3384,Z6893,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z7327,(R u65 Z32 65)⟩,⟨(R u20 Z922 20),(R Z5043 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1870 u68 68),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2695,Z6434,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z326 71),Z3831,(R Z7589 u28 28),(R u71 Z326 71)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),Z6622,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4276 u90 90) u106 106),Z7771,(R u76 Z595 76)⟩,⟨(R Z1469 u30 30),(R Z5401 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2313,(R Z6016 u68 68),Z2313,Z2313⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6829 u28 28) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4644,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R (R Z5531 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6240,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,Z6929,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,Z7399,(R u65 Z69 65)⟩,⟨(R u20 Z983 20),(R Z5210 u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1920 u117 117),(R (R Z5731 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2743,Z6484,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z362 71),Z3873,Z7628,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5320 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R Z5839 u117 117),Z2074,Z2074⟩,⟨(R u121 Z2958 121),Z6683,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z635,(R Z4348 u91 91),Z7835,Z635⟩,⟨(R u126 Z1542 126),(R Z5437 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),Z6054,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3209 126),(R (R Z6847 u28 28) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1724,(R (R Z5576 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2584,Z6304,Z2584,Z2584⟩,⟨Z3503,(R Z6995 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3754,Z7501,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u117 117),Z5247,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1954,(R (R Z5755 u106 106) u107 107),Z1954,Z1954⟩,⟨(R (R Z2821 u117 117) u120 120),Z6520,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4087 u107 107),Z7702,(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R Z5356 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2145,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2145,Z2145⟩,⟨(R u57 Z3021 57),(R Z6743 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4435 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5467 u91 91) u106 106),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6108,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3331,(R Z6875 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z811,(R Z4954 u91 91),Z811,Z811⟩,⟨(R Z1763 u106 106),Z5636,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2634 u35 35),Z6352,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3566,(R Z7097 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7249 u28 28),(R u1 Z15 1)⟩,⟨Z882,(R Z5015 u106 106),Z882,Z882⟩,⟨Z1838,(R (R Z5676 u107 107) u117 117),Z1838,Z1838⟩,⟨(R u20 Z2670 20),Z6407,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z305 7),Z3805,Z7561,(R u7 Z305 7)⟩,⟨Z1113,(R (R Z5273 u106 106) u117 117),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z5789 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2897 56),(R Z6562 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u76 Z573 76),Z4228,(R Z7745 u28 28),(R u76 Z573 76)⟩,⟨Z1353,(R (R Z5382 u90 90) u107 107),Z1353,Z1353⟩,⟨Z2256,(R Z5986 u68 68),Z2256,Z2256⟩,⟨Z3116,(R (R Z6808 u28 28) u68 68),Z3116,Z3116⟩⟩,⟨⟨Z705,(R (R Z4555 u106 106) u107 107),Z705,Z705⟩,⟨Z1644,(R (R Z5495 u91 91) u117 117),Z1644,Z1644⟩,⟨Z2495,Z6188,Z2495,Z2495⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,Z7348,(R u1 Z36 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5050 u63 63) u127 127),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1877,(R (R Z5713 u106 106) u117 117),Z1877,Z1877⟩,⟨(R (R Z2715 u84 84) u120 120),Z6443,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3837,(R Z7594 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6656,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4291 u90 90),Z7803,Z599⟩,⟨Z1484,(R Z5406 u90 90),Z1484,Z1484⟩,⟨Z2328,(R Z6026 u68 68),Z2328,Z2328⟩,⟨(R u126 Z3197 126),(R Z6834 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4659 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2525 57),(R Z6254 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3452,Z6937,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,Z7439,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5221 u63 63) u91 91) u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R u62 Z2777 62),(R Z6494 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z369 71),Z3877,Z7663,(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),(R (R Z5846 u63 63) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2962 121),Z6694,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,Z4375,Z7845,Z647⟩,⟨Z1555,(R Z5446 u91 91),Z1555,Z1555⟩,⟨Z2401,(R Z6062 u28 28),Z2401,Z2401⟩,⟨(R u126 Z3306 126),(R Z6853 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z788,(R (R Z4732 u63 63) u127 127),Z788,Z788⟩,⟨Z1734,(R (R Z5597 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2596,Z6316,Z2596,Z2596⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z267,Z3759,Z7514,Z267⟩,⟨Z1077,Z5253,Z1077,Z1077⟩,⟨Z1962,(R Z5761 u106 106),Z1962,Z1962⟩,⟨(R u56 Z2832 56),Z6526,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z440,(R Z4107 u117 117),Z7710,Z440⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5361 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2160,Z5906,Z2160,Z2160⟩,⟨(R u57 Z3034 57),(R Z6759 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z683,(R (R Z4467 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2461,Z6122,Z2461,Z2461⟩,⟨Z3351,(R Z6879 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R Z4958 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1797 99),(R Z5643 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2642 99),(R Z6362 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3572,Z7123,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7267,(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 Z1846 99),(R (R Z5686 u63 63) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u56 Z2678 56),(R Z6411 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3823,Z7573,(R u7 Z316 7)⟩,⟨Z1118,(R Z5279 u107 107),Z1118,Z1118⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5796 u107 107),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6584,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4249 u63 63) u127 127),(R Z7759 u28 28),(R u76 Z579 76)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,(R (R Z5992 u28 28) u68 68),Z2285,Z2285⟩,⟨Z3120,(R Z6814 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1651,Z1651⟩,⟨Z2500,Z6212,Z2500,Z2500⟩,⟨Z3417,Z6902,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7368,(R u1 Z40 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5195 u90 90),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1893,(R Z5718 u107 107),Z1893,Z1893⟩,⟨Z2723,Z6450,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z337 7),Z3859,Z7603,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),(R (R Z5822 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2950 121),Z6668,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z621,(R (R (R Z4309 u63 63) u90 90) u127 127),Z7809,Z621⟩,⟨Z1495,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1495,Z1495⟩,⟨Z2339,Z6036,Z2339,Z2339⟩,⟨(R u126 Z3201 126),(R Z6838 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4672 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5559,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2547 121),Z6276,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3469,Z6959,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3733,Z7463,(R u20 Z160 20)⟩,⟨Z1046,(R Z5231 u117 117),Z1046,Z1046⟩,⟨Z1940,Z5741,Z1940,Z1940⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6500,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4055,(R Z7691 u28 28),(R u1 Z392 1)⟩,⟨(R u20 Z1187 20),(R Z5344 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2086 57),(R Z5853 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6708,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,Z4396,Z652,Z652⟩,⟨Z1565,(R Z5456 u91 91),Z1565,Z1565⟩,⟨(R Z2425 u63 63),Z6082,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3319,(R Z6859 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z796 76),Z4929,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1750,Z5606,Z1750,Z1750⟩,⟨Z2607,Z6330,Z2607,Z2607⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z287,Z3764,Z7520,Z287⟩,⟨(R Z1097 u30 30),(R Z5258 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,(R Z5768 u106 106),Z1968,Z1968⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6532,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4191 u90 90),Z7725,(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5367 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z5947,Z2202,Z2202⟩,⟨(R Z3092 u64 64),(R Z6777 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z687,(R Z4516 u106 106),Z687,Z687⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5477 u91 91) u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6132 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3359,Z6885,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4962 u91 91) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R Z5652 u63 63) u127 127),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2646,Z6378,Z2646,Z2646⟩,⟨Z3593,Z7147,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,Z7298,(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z5037,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u99 Z1852 99),Z5696,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6420,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3827,Z7584,(R u71 Z321 71)⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨(R u71 Z2018 71),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),Z6596,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4263 u90 90),(R Z7763 u28 28),(R u76 Z588 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5395 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6010 u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6820 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4616 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1655,(R (R Z5520 u63 63) u127 127),Z1655,Z1655⟩,⟨Z2504,Z6228,Z2504,Z2504⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z7388,(R u1 Z45 1)⟩,⟨(R u20 Z976 20),(R (R Z5204 u90 90) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1899,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1899,Z1899⟩,⟨Z2735,Z6464,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),Z3863,Z7624,(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R Z5316 u90 90) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R Z5833 u117 117),Z2061,Z2061⟩,⟨(R u121 Z2954 121),Z6678,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z628,(R Z4319 u91 91),Z7814,Z628⟩,⟨(R u126 Z1530 126),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2346,Z6046,Z2346,Z2346⟩,⟨(R u126 Z3205 126),(R (R Z6843 u28 28) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4689 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z5570,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2566,Z6292,Z2566,Z2566⟩,⟨Z3475,Z6976,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3739,(R Z7491 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5241,Z1054,Z1054⟩,⟨(R Z1950 u46 46),(R Z5748 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2792 62),Z6514,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4064 u91 91),(R Z7695 u28 28),(R u65 Z421 65)⟩,⟨(R u56 Z1197 56),(R Z5352 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2095 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6719 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z663,(R (R Z4419 u63 63) u127 127),Z663,Z663⟩,⟨(R Z1579 u63 63),(R Z5462 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6092,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3323,(R Z6869 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z800,(R (R Z4942 u90 90) u106 106),Z800,Z800⟩,⟨(R Z1759 u106 106),(R Z5623 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2612,Z6340,Z2612,Z2612⟩,⟨Z3531,Z7076,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z292,Z3780,(R Z7526 u28 28),Z292⟩,⟨(R Z1102 u30 30),Z5263,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1973,(R Z5774 u106 106),Z1973,Z1973⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6548 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4199,Z7729,(R (R Z491 u90 90) u106 106)⟩,⟨(R u121 Z1279 121),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R Z5964 u68 68),Z2243,Z2243⟩,⟨Z3102,(R Z6793 u68 68),Z3102,Z3102⟩⟩,⟨⟨Z695,Z4528,Z695,Z695⟩,⟨Z1635,(R Z5486 u91 91),Z1635,Z1635⟩,⟨Z2482,Z6160,Z2482,Z2482⟩,⟨Z3376,Z6889,Z3376,Z3376⟩⟩,⟨⟨Z859,Z4986,Z859,Z859⟩,⟨Z1830,(R (R Z5662 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u99 Z2651 99),Z6384,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3606,Z7165,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z877 20),(R Z5008 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1835,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1835,Z1835⟩,⟨Z2661,Z6400,Z2661,Z2661⟩⟩,⟨⟨Z297,Z3789,Z7557,Z297⟩,⟨Z1108,(R Z5269 u106 106),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R Z5784 u106 106) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2888 56),(R Z6555 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4220 u107 107),(R Z7742 u28 28),(R Z518 u12 12)⟩,⟨(R Z1312 u28 28),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2250,(R Z5978 u68 68),Z2250,Z2250⟩,⟨Z3107,(R Z6804 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z702,Z4547,Z702,Z702⟩,⟨Z1641,(R Z5492 u91 91),Z1641,Z1641⟩,⟨Z2489,Z6176,Z2489,Z2489⟩,⟨Z3385,Z6895,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z7332,(R u65 Z33 65)⟩,⟨(R u20 Z926 20),Z5045,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R (R Z5707 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2700,Z6436,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z330 71),Z3832,(R Z7591 u28 28),(R u71 Z330 71)⟩,⟨Z1129,(R (R Z5297 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2030,(R (R Z5807 u107 107) u117 117),Z2030,Z2030⟩,⟨(R u57 Z2943 57),Z6624,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4279 u90 90) u107 107),Z7785,(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2316 u46 46),(R Z6020 u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u62 Z3181 62),(R Z6830 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4645 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z5538 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6244,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,Z6930,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7400,(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R Z5211 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1921 u117 117),Z5732,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2744,Z6486,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z363 71),Z3874,(R Z7633 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z5321 u90 90) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z5841,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2959 121),Z6688,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z641,(R (R Z4356 u91 91) u117 117),Z7836,Z641⟩,⟨(R u126 Z1546 126),(R (R Z5439 u91 91) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z6056,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3210 126),(R Z6848 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1726,(R (R Z5580 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2585,Z6306,Z2585,Z2585⟩,⟨Z3505,(R Z6996 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3756,Z7503,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5248 u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1955,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1955,Z1955⟩,⟨Z2825,Z6523,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z4095,Z7703,(R u65 Z430 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5357 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2151,Z5890,Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z6752 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z679,Z4443,Z679,Z679⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5468 u91 91) u106 106),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6114,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3333,(R Z6876 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),(R Z4955 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),(R (R Z5637 u63 63) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,Z6356,Z2635,Z2635⟩,⟨Z3568,Z7102,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7252 u28 28),(R u1 Z16 1)⟩,⟨Z883,(R (R (R Z5020 u63 63) u106 106) u127 127),Z883,Z883⟩,⟨(R Z1843 u35 35),(R Z5678 u107 107),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u56 Z2672 56),Z6408,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z306 7),Z3806,Z7566,(R u7 Z306 7)⟩,⟨Z1114,(R Z5275 u106 106),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6568 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4231,(R Z7746 u28 28),(R u76 Z575 76)⟩,⟨Z1358,(R (R Z5383 u90 90) u107 107),Z1358,Z1358⟩,⟨Z2259,(R Z5988 u68 68),Z2259,Z2259⟩,⟨Z3117,(R Z6809 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4576 u106 106) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1646,Z1646⟩,⟨Z2497,Z6190,Z2497,Z2497⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7354 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1879,(R Z5715 u106 106),Z1879,Z1879⟩,⟨(R (R Z2717 u84 84) u120 120),Z6444,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z334,Z3840,(R Z7595 u28 28),Z334⟩,⟨(R u7 Z1139 7),(R Z5303 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2042 56),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2947 57),Z6660,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z606,(R Z4292 u90 90),Z7804,Z606⟩,⟨Z1485,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1485,Z1485⟩,⟨Z2332,(R Z6028 u68 68),Z2332,Z2332⟩,⟨(R u126 Z3198 126),(R Z6835 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4660 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z6256 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3454,Z6940,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3725,(R Z7445 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5222,Z1023,Z1023⟩,⟨Z1928,(R (R Z5737 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2780 62),(R Z6495 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z370 71),Z3878,Z7678,(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),(R Z5848 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2963 121),Z6698,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z649,(R Z4383 u106 106),Z7846,Z649⟩,⟨Z1558,(R Z5449 u91 91),Z1558,Z1558⟩,⟨Z2402,(R Z6064 u28 28),Z2402,Z2402⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6854 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z790 76),(R Z4922 u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1735,Z5601,Z1735,Z1735⟩,⟨Z2598,Z6318,Z2598,Z2598⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z268,Z3760,Z7516,Z268⟩,⟨Z1079,(R Z5254 u117 117),Z1079,Z1079⟩,⟨Z1963,(R (R Z5764 u106 106) u117 117),Z1963,Z1963⟩,⟨Z2837,Z6527,Z2837,Z2837⟩⟩,⟨⟨Z450,(R Z4108 u117 117),Z7718,Z450⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),Z5910,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3046 121),(R (R Z6769 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z684,Z4471,Z684,Z684⟩,⟨Z1606,(R (R Z5473 u91 91) u107 107),Z1606,Z1606⟩,⟨Z2463,Z6124,Z2463,Z2463⟩,⟨Z3352,(R Z6880 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R Z4959 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R Z5646 u63 63) u127 127),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2643,(R Z6364 u28 28),Z2643,Z2643⟩,⟨Z3574,(R Z7129 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7283,(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5032 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u99 Z1847 99),(R Z5689 u117 117),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6412 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R Z7578 u28 28),(R u7 Z317 7)⟩,⟨Z1119,(R Z5283 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z5797 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6586,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4251 u63 63) u127 127),(R Z7760 u28 28),(R u76 Z582 76)⟩,⟨(R Z1364 u28 28),(R Z5390 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2286 76),(R Z5996 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3121,(R Z6816 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z716 7),(R Z4595 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,Z5513,Z1652,Z1652⟩,⟨Z2501,Z6216,Z2501,Z2501⟩,⟨Z3422,Z6905,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7372,(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z5197 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,(R Z5719 u107 107),Z1894,Z1894⟩,⟨Z2729,Z6452,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z338 7),Z3860,Z7607,(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R Z5824 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z6672,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z623,(R (R (R Z4311 u63 63) u90 90) u127 127),Z7810,Z623⟩,⟨Z1496,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1496,Z1496⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u126 Z3202 126),(R (R Z6839 u28 28) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z754,(R Z4679 u117 117),Z754,Z754⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5562 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2548 121),Z6280,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3735,Z7466,(R Z163 u12 12)⟩,⟨Z1047,(R (R Z5234 u63 63) u127 127),Z1047,Z1047⟩,⟨(R Z1945 u46 46),(R (R Z5742 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6502,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4056,(R Z7692 u28 28),(R u1 Z398 1)⟩,⟨(R u56 Z1191 56),(R Z5346 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6710,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,Z4399,Z653,Z653⟩,⟨Z1574,(R Z5457 u91 91),Z1574,Z1574⟩,⟨(R Z2427 u63 63),Z6083,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3320,(R Z6860 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z797 76),(R Z4933 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1751,(R (R Z5607 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2608,Z6332,Z2608,Z2608⟩,⟨Z3525,Z7059,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z288,Z3775,Z7521,Z288⟩,⟨(R Z1098 u30 30),Z5260,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1969,(R (R Z5770 u106 106) u117 117),Z1969,Z1969⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6534 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4192 u90 90),Z7726,(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,Z5950,Z2208,Z2208⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6781 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z689,(R Z4519 u107 107),Z689,Z689⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5479 u91 91) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6136,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5658,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u99 Z2647 99),Z6380,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3594,Z7158,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3663,Z7308,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5038 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1855,(R (R Z5697 u63 63) u127 127),Z1855,Z1855⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6428,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3828,Z7586,(R u71 Z322 71)⟩,⟨Z1125,(R (R Z5291 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R Z5802 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4267 u90 90),(R Z7764 u28 28),(R u76 Z591 76)⟩,⟨Z1447,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1447,Z1447⟩,⟨Z2295,(R Z6011 u68 68),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6821 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,Z5521,Z1656,Z1656⟩,⟨Z2505,Z6232,Z2505,Z2505⟩,⟨Z3428,Z6921,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7390,(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R Z5206 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1902,Z5727,Z1902,Z1902⟩,⟨Z2738,Z6472,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),Z3864,Z7625,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2955 121),Z6680,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R Z4325 u91 91),Z7815,Z629⟩,⟨(R u126 Z1535 126),(R Z5431 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2347,Z6048,Z2347,Z2347⟩,⟨(R u126 Z3206 126),(R (R Z6844 u28 28) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4691 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R (R Z5571 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2576,Z6294,Z2576,Z2576⟩,⟨Z3498,Z6979,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3741,Z7496,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R Z5243 u117 117),Z1060,Z1060⟩,⟨Z1951,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1951,Z1951⟩,⟨(R u126 Z2815 126),Z6515,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4068,(R Z7696 u28 28),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5353 u90 90) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2126 121),(R (R Z5862 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6721 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4420 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1581,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1581,Z1581⟩,⟨(R Z2449 u107 107),Z6094,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3324,(R Z6870 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z802 76),(R Z4946 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1760 u106 106),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6342,Z2613,Z2613⟩,⟨Z3534,Z7077,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z293,Z3782,(R Z7527 u28 28),Z293⟩,⟨Z1103,(R Z5264 u117 117),Z1103,Z1103⟩,⟨Z1974,(R Z5777 u106 106),Z1974,Z1974⟩,⟨(R u56 Z2881 56),(R Z6549 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z493,Z4200,Z7730,Z493⟩,⟨(R u121 Z1280 121),(R (R Z5374 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,(R Z5968 u68 68),Z2244,Z2244⟩,⟨Z3103,(R Z6795 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z696,Z4531,Z696,Z696⟩,⟨Z1637,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1637,Z1637⟩,⟨Z2485,Z6162,Z2485,Z2485⟩,⟨Z3378,Z6890,Z3378,Z3378⟩⟩,⟨⟨Z864,(R (R Z4990 u63 63) u127 127),Z864,Z864⟩,⟨Z1831,(R (R Z5663 u106 106) u107 107),Z1831,Z1831⟩,⟨(R u99 Z2655 99),Z6386,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3609,Z7166,Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39290 ok39290)
